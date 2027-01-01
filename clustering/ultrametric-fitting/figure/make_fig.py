"""Figure 1 and the numbers quoted in Section 10.

LP relaxation with the height set L0 (the distinct input values), average-distance
rounding with threshold 1/12.  Every tree (ours and the three linkages) is then given
the heights that are optimal for it: a weighted isotonic regression along the tree.
Usage: python make_fig.py run | plot
"""
import sys, os, json, numpy as np, multiprocessing as mp
H = os.path.dirname(os.path.abspath(__file__)); N = 60
def inst(seed):
    z = np.repeat(range(4), [3, 3, 2, 2]); n = len(z)
    T = np.array([[1., 2.4, 4.2, 4.2], [2.4, 1.2, 4.2, 4.2], [4.2, 4.2, 1.1, 3.], [4.2, 4.2, 3., .9]])
    r = np.random.default_rng(seed); D = np.triu(T[z][:, z] + r.normal(0, .5, (n, n)), 1)
    m = np.triu(r.random((n, n)) < .16, 1); D = np.where(m, r.uniform(.3, 5, (n, n)), D)
    D = np.round(np.maximum(D + D.T, .1), 1); np.fill_diagonal(D, 0); return D
def fit(D):
    import scipy.sparse as sp; from scipy.optimize import linprog
    n = len(D); pr = [(i, j) for i in range(n) for j in range(i + 1, n)]; idx = {p: k for k, p in enumerate(pr)}
    idx.update({(j, i): k for (i, j), k in list(idx.items())}); y = np.array([D[p] for p in pr]); L = np.unique(y); m = len(L); E = len(pr)
    I, J, V, r = [], [], [], 0
    for s in range(m - 1):
        for i, j in pr:
            for k in range(n):
                if k in (i, j): continue
                for e, sg in ((idx[i, j], 1), (idx[i, k], -1), (idx[k, j], -1)):
                    h = range(s + 1, m); I += [r] * len(h); J += [e * m + a for a in h]; V += [sg] * len(h)
                r += 1
    A = sp.csr_matrix((V, (I, J)), (r, E * m)); Q = sp.csr_matrix((np.ones(E * m), (np.repeat(range(E), m), range(E * m))), (E, E * m))
    z = linprog(((L[None] - y[:, None]) ** 2).ravel(), A_ub=A, b_ub=np.zeros(r), A_eq=Q, b_eq=np.ones(E), bounds=(0, 1), method='highs')
    P = z.x.reshape(E, m); U = np.zeros((n, n)); cl = [[i] for i in range(n)]
    for s in range(m):
        x = np.zeros((n, n))
        for (i, j) in pr: x[i, j] = x[j, i] = P[idx[i, j], s + 1:].sum()
        go = True
        while go:
            go = False
            for a in range(len(cl)):
                for b in range(a):
                    if x[np.ix_(cl[a], cl[b])].mean() <= 1 / 12 + 1e-9:
                        for i in cl[a]:
                            for j in cl[b]: U[i, j] = U[j, i] = L[s]
                        cl[b] += cl[a]; cl.pop(a); go = True; break
                if go: break
    return U, z.fun, sse(U, D)
def sse(U, D): iu = np.triu_indices(len(D), 1); return float(((U - D)[iu] ** 2).sum())
def ultra(U): return bool((U[:, :, None] <= np.maximum(U[:, None, :], U.T[None]) + 1e-9).all())
def refit(U, D):
    """Optimal heights for the tree of the ultrametric U (parent >= child), by pooling."""
    V = np.zeros_like(U)
    def rec(S):                       # returns blocks [sum, count, pairs, child blocks]
        if len(S) == 1: return []
        h = U[np.ix_(S, S)].max(); parts = []; rest = list(S)
        while rest: c = [j for j in rest if j == rest[0] or U[rest[0], j] < h]; parts.append(c); rest = [j for j in rest if j not in c]
        pr = [(i, j) for a in range(len(parts)) for b in range(a) for i in parts[a] for j in parts[b]]
        kids = [k for c in parts for k in rec(c)]; b = [sum(D[p] for p in pr), len(pr), pr, kids]
        while b[3]:
            m = max(b[3], key=lambda k: k[0] / k[1])
            if m[0] / m[1] <= b[0] / b[1]: break
            b[3].remove(m); b[0] += m[0]; b[1] += m[1]; b[2] += m[2]; b[3] += m[3]
        return [b]
    st = rec(list(range(len(D))))
    while st:
        b = st.pop(); st += b[3]
        for i, j in b[2]: V[i, j] = V[j, i] = max(0, b[0] / b[1])
    assert ultra(V); return V
def one(seed):
    from scipy.cluster.hierarchy import linkage, cophenet; from scipy.spatial.distance import squareform
    D = inst(seed); U, B, c = fit(D); o = sse(refit(U, D), D); w = {}
    for k in ('average', 'complete', 'single'):
        C = squareform(cophenet(linkage(squareform(D), k))); w[k] = [sse(C, D), sse(refit(C, D), D)]
    return dict(seed=seed, lp=B, rounded=c, ours=o, **w)
def run():
    with mp.Pool(4) as p: R = p.map(one, range(N))
    json.dump(R, open(H + '/data.json', 'w'), indent=0); q = lambda k: np.array([r[k][1] / r['ours'] for r in R])
    print('rounded = LP optimum:', sum(r['rounded'] <= r['lp'] + 1e-6 for r in R), 'worst rounded/LP', max(r['rounded'] / r['lp'] for r in R))
    for k in ('average', 'complete', 'single'): a = q(k); print(k, 'median %.2f max %.2f min %.3f' % (np.median(a), a.max(), a.min()), '>5%:', int((a > 1.05).sum()), 'raw median %.2f' % np.median([r[k][0] / r['ours'] for r in R]))
def plot():
    import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
    from scipy.cluster.hierarchy import linkage, dendrogram; from scipy.spatial.distance import squareform
    plt.rcParams.update({'font.family': 'serif', 'font.serif': ['STIXGeneral'], 'mathtext.fontset': 'stix', 'font.size': 8, 'axes.linewidth': .6, 'xtick.major.width': .6, 'ytick.major.width': .6, 'pdf.fonttype': 42})
    BL, OR, PU, GR, INK = '#1F5FA8', '#D07A1E', '#7D5BA6', '#6B7682', '#1B2A3A'
    R = json.load(open(H + '/data.json')); D = inst(36); U, B, c = fit(D); V = refit(U, D); f = plt.figure(figsize=(6.5, 2.0)); t = lambda ax, a, s: ax.set_title(f'({a}) {s}', fontsize=8, color=INK, loc='left', pad=5)
    for x, M, a, s in ((0, D, 'a', 'input $D$'), (.49, V, 'c', 'fitted $U$')):
        ax = f.add_axes([x, .06, .215, .74]); ax.imshow(M, cmap='YlGnBu_r', vmin=0, vmax=5.2); ax.set_xticks([]); ax.set_yticks([]); [q.set_visible(False) for q in ax.spines.values()]; t(ax, a, s)
    ax = f.add_axes([.285, .06, .175, .74]); dendrogram(linkage(squareform(V, checks=False), 'single'), ax=ax, no_labels=True, color_threshold=0, above_threshold_color=BL); [l.set_linewidth(1.3) for l in ax.collections]; ax.set_ylim(0, 4.8); ax.set_ylabel('merge height', fontsize=7.5); ax.yaxis.set_label_coords(-.21, .45); ax.tick_params(labelsize=7); [ax.spines[k].set_visible(False) for k in ('top', 'right', 'bottom')]; t(ax, 'b', 'its tree')
    ax = f.add_axes([.775, .17, .225, .63])
    for k, n, col in (('average', 'average linkage', OR), ('complete', 'complete linkage', PU), ('single', 'single linkage', GR)): ax.plot(range(1, N + 1), sorted(r[k][1] / r['ours'] for r in R), color=col, lw=1.5, label=n)
    ax.axhline(1, color=BL, lw=1.5); ax.set_ylim(.9, 2.6); ax.set_yticks([1, 1.5, 2, 2.5]); ax.set_xticks([1, 30, 60]); ax.tick_params(labelsize=7); ax.set_xlabel('instance (sorted)', labelpad=1, fontsize=7.5); [ax.spines[k].set_visible(False) for k in ('top', 'right')]; ax.legend(fontsize=6.6, loc='upper left', frameon=False, handlelength=1.1, labelspacing=.2, borderaxespad=0); t(ax, 'd', 'error relative to ours')
    f.savefig(H + '/fig1.pdf'); f.savefig(H + '/fig1.png', dpi=170); print('example', B, c, sse(V, D), R[36])
if __name__ == '__main__': globals()[sys.argv[1]]()

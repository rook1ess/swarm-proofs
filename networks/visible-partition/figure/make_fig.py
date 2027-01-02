"""Overview figure: one network, its visible classes as the density grows, and the thresholds.

(a) One network with 140 vertices drawn from the model of Example 1.2 in the paper at density 10.
    The labels are pairs of signs (x1, x2) with the intensities (1 + x1 y1 / 2)(1 + x2 y2 / 4).
(b) The visible quotient of this model. It changes at the densities 4 and 16.
(c) Numerical values for the recovery threshold of the symmetric block model, divided by the
    Kesten-Stigum value, from thresholds.csv: the mean degree at which the Bethe potential vanishes
    on one branch of solutions, as in Figure 2 of the paper. Floating-point values from population
    dynamics. Up to their error they are upper bounds for the threshold.

Usage: python make_fig.py        needs numpy, scipy, matplotlib and networkx
"""
import csv, os
import numpy as np, networkx as nx
import matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
from matplotlib.patches import Rectangle
from scipy.interpolate import PchipInterpolator

HERE = os.path.dirname(os.path.abspath(__file__))
INK, MUTED = '#1B2A3A', '#5D6976'
LABELS = ['#1F5FA8', '#8DB9E6', '#B9541B', '#F2B184']          # (+,+) (+,-) (-,+) (-,-)
RAMP = ['#7FB2EA', '#4C93DD', '#2A6DBB', '#194D8C', '#0B2A55']  # q = 5, 6, 8, 10, 20
HEAT = LinearSegmentedColormap.from_list('heat', ['#F4F7FB', '#BCD3EE', '#5E93CF', '#1F5FA8', '#0F3767'])
SIGNS = np.array([[1, 1], [1, -1], [-1, 1], [-1, -1]])
B = (1 + np.outer(SIGNS[:, 0], SIGNS[:, 0]) / 2) * (1 + np.outer(SIGNS[:, 1], SIGNS[:, 1]) / 4)

plt.rcParams.update({'font.family': 'serif', 'font.serif': ['STIXGeneral'], 'mathtext.fontset': 'stix',
                     'font.size': 8, 'axes.linewidth': .6, 'xtick.major.width': .6, 'ytick.major.width': .6,
                     'xtick.major.size': 2.5, 'ytick.major.size': 2.5, 'text.color': INK})

def title(fig, x, letter, text):
    fig.text(x, .945, f'({letter}) {text}', fontsize=8.6, color=INK, ha='left', va='center')

def network(ax, n=140, t=10, seed=5):
    rng = np.random.default_rng(seed)
    s = np.repeat(range(4), n // 4)
    edges = [(i, j) for i in range(n) for j in range(i) if rng.random() < t * B[s[i], s[j]] / (n - 1)]
    G = nx.Graph(edges); G.add_nodes_from(range(n))
    pos = nx.spring_layout(G, k=.36, iterations=300, seed=seed)
    P = np.array([pos[i] for i in range(n)])
    axis = np.linalg.svd(P - P.mean(0), full_matrices=False)[2]
    P = (P - P.mean(0)) @ axis.T
    if P[s < 2, 0].mean() > P[s >= 2, 0].mean(): P[:, 0] *= -1
    for i, j in edges: ax.plot(*P[[i, j]].T, color='#8B97A3', lw=.28, alpha=.45, zorder=1)
    o = rng.permutation(n)
    ax.scatter(P[o, 0], P[o, 1], s=15, c=[LABELS[s[i]] for i in o], edgecolors='white', linewidths=.45, zorder=2)
    ax.set_aspect('equal'); ax.axis('off'); ax.margins(.02)

def quotient(ax, M, colours):
    k = len(M); ax.set_xlim(-.14, 1); ax.set_ylim(1, -.14); ax.set_aspect('equal'); ax.axis('off')
    for i in range(k):
        for j in range(k):
            v = M[i, j]
            ax.add_patch(Rectangle((j / k, i / k), 1 / k, 1 / k, fc=HEAT((v - .25) / 1.75), ec='white', lw=.8))
            ax.text((j + .5) / k, (i + .52) / k, f'{v:g}'.replace('0.', '.') if k == 4 else f'{v:g}',
                    ha='center', va='center', fontsize=8 if k < 4 else 4.5, color='white' if v > 1.05 else INK)
    m = len(colours)
    for i, c in enumerate(colours):
        ax.add_patch(Rectangle((-.10, i / m), .065, 1 / m, fc=c, ec='white', lw=.6))
        ax.add_patch(Rectangle((i / m, -.10), 1 / m, .065, fc=c, ec='white', lw=.6))

def main():
    f = plt.figure(figsize=(6.5, 2.15))
    title(f, .004, 'a', 'one network, four labels')
    network(f.add_axes([.0, .03, .285, .86]))
    title(f, .318, 'b', 'what it shows at density $t$')
    two = np.array([[1.5, .5], [.5, 1.5]])
    for x, M, c, s in ((.318, np.ones((1, 1)), ['#8A94A0'], 'one class'), (.448, two, [LABELS[0], LABELS[2]], 'two classes'),
                       (.578, B, LABELS, 'four classes')):
        quotient(f.add_axes([x, .33, .112, .50]), M, c)
        f.text(x + .061, .262, s, ha='center', va='center', fontsize=7.4, color=INK)
    ax = f.add_axes([.327, .155, .363, .05]); ax.set_xlim(0, 3); ax.set_ylim(0, 1); ax.axis('off')
    ax.annotate('', (3.0, .5), (0, .5), arrowprops=dict(arrowstyle='-|>,head_width=.13,head_length=.32', lw=.8, color=INK, shrinkA=0, shrinkB=0))
    for x, s in ((1.0, '4'), (2.07, '16')):
        ax.plot([x, x], [.02, .98], color=INK, lw=.9, clip_on=False)
        ax.text(x, -.65, s, ha='center', va='top', fontsize=7.4)
    ax.text(3.03, .5, '$t$', ha='left', va='center', fontsize=8.4)
    title(f, .745, 'c', 'numerical thresholds')
    ax = f.add_axes([.800, .175, .158, .685])
    D = {}
    for r in csv.DictReader(open(HERE + '/thresholds.csv')): D.setdefault(int(r['q']), []).append((float(r['lambda']), float(r['ratio'])))
    ax.axhline(1, color=MUTED, lw=.8, ls=(0, (4, 2.2)))
    ax.text(1, 1.012, 'Kesten–Stigum', ha='right', va='bottom', fontsize=6.8, color=MUTED)
    grid = np.linspace(0, 1, 200)
    for (q, p), c in zip(D.items(), RAMP):
        x, y = np.array(p + [(1, 1)]).T
        ax.plot(grid, PchipInterpolator(x, y)(grid), color=c, lw=1.5, solid_capstyle='round', clip_on=False)
        ax.text(-.05, y[0] + {5: .008, 6: -.008}.get(q, 0), f'$q={q}$', fontsize=7, ha='right', va='center')
    ax.text(.53, .645, '$\\lambda^2 \\hat d$', fontsize=8.4, ha='left', va='center')
    ax.set_xlim(0, 1); ax.set_ylim(.5, 1.04); ax.set_xticks([0, .5, 1]); ax.set_xticklabels(['0', '$\\lambda$', '1'])
    ax.yaxis.tick_right(); ax.set_yticks([.5, .6, .7, .8, .9, 1]); ax.set_yticklabels(['0.5', '', '', '', '', '1'])
    ax.tick_params(labelsize=7.4, colors=INK)
    for k in ('top', 'left'): ax.spines[k].set_visible(False)
    for k in ('right', 'bottom'): ax.spines[k].set_color(INK)
    f.savefig(HERE + '/overview.png', dpi=270, facecolor='white')

if __name__ == '__main__': main()

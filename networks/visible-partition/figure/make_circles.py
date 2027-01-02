"""Opening figure: the same people at three densities, and the circles that can be recognized.

The model is Example 1.2 of the paper with 136 vertices. The labels are pairs of signs (x1, x2) with
the intensities (1 + x1 y1 / 2)(1 + x2 y2 / 4). In a large network no circle can be recognized up to
density 4, two can between 4 and 16, and all four above 16. The same random numbers are used at the
three densities, so links are only added from left to right. The positions show the true circles; the
network itself carries no positions.

Usage: python make_circles.py        needs numpy and matplotlib
"""
import os
import numpy as np
import matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt
from PIL import Image

HERE = os.path.dirname(os.path.abspath(__file__))
INK, GREY = '#1B2A3A', ['#8A94A0'] * 4
TWO = ['#1F5FA8', '#1F5FA8', '#B9541B', '#B9541B']
FOUR = ['#1F5FA8', '#8DB9E6', '#B9541B', '#F2B184']            # (+,+) (+,-) (-,+) (-,-)
PANELS = [(3, GREY, 'no circle can be recognized'), (10, TWO, 'two circles can be recognized'),
          (20, FOUR, 'all four can be recognized')]

plt.rcParams.update({'font.family': 'serif', 'font.serif': ['STIXGeneral'], 'mathtext.fontset': 'stix'})

def main(q=4, m=34, seed=11):
    rng = np.random.default_rng(seed)
    n, z = q * m, np.repeat(np.arange(q), m)
    signs = np.array([[1, 1], [1, -1], [-1, 1], [-1, -1]])
    B = (1 + np.outer(signs[:, 0], signs[:, 0]) / 2) * (1 + np.outer(signs[:, 1], signs[:, 1]) / 4)
    centre = np.array([[-1.25, .92], [-1.25, -.92], [1.25, .92], [1.25, -.92]])
    r, a = .80 * np.sqrt((np.arange(m) + .6) / m), np.arange(m) * 2.39996
    P = np.concatenate([centre[k] + np.c_[r * np.cos(a + k), r * np.sin(a + k)] * [1.18, .98] for k in range(q)])
    P += rng.normal(0, .035, (n, 2))
    U = np.triu(rng.random((n, n)), 1)
    fig, axes = plt.subplots(1, 3, figsize=(6.5, 2.34))
    for ax, (t, colours, text) in zip(axes, PANELS):
        I, J = np.where((U > 0) & (U < t * B[z][:, z] / (n - 1)))
        print(f'density {t}: {2 * len(I) / n:.1f} links per person in this drawing')
        for i, j in zip(I, J): ax.plot(*P[[i, j]].T, color='#8B97A3', lw=.3, alpha={3: .7, 10: .5, 20: .32}[t], zorder=1)
        ax.scatter(*P.T, s=13, c=[colours[k] for k in z], edgecolors='white', linewidths=.45, zorder=2)
        ax.set_aspect('equal'); ax.axis('off'); ax.set_xlim(-2.35, 2.35); ax.set_ylim(-2.02, 1.95)
        ax.set_title(f'about {t} links per person', fontsize=10, color=INK, pad=3)
        ax.text(0, -2.1, text, ha='center', va='top', fontsize=10, color=INK, weight='bold')
    fig.subplots_adjust(left=.005, right=.995, top=.915, bottom=.085, wspace=.02)
    fig.savefig(HERE + '/circles.png', dpi=270, facecolor='white')
    image = Image.open(HERE + '/circles.png').convert('RGB')    # fewer colours make a smaller file
    image.quantize(128).save(HERE + '/circles.png', optimize=True)

if __name__ == '__main__': main()

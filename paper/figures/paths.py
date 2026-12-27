"""Exponents that attain the speed limit, and paths of the product, L = 2."""
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np

navy, teal, rust = '#102f49', '#00766c', '#a3421e'
sing = np.array([2.0, 1.0])


def path(p, eps=1e-3, step=2e-4):
    """Product of the two modes from eps times weights with P ~ target."""
    p = np.array(p, float)[:, None]
    share = sing**(1 / (1 / p).sum())
    w = eps * (share / share.sum())**(1 / p)
    out = [w.prod(0)]
    while np.abs(sing - out[-1]).max() > 4e-3:
        grad = (sing - out[-1]) * w[::-1]
        move = (np.abs(grad) / np.abs(grad).max(1)[:, None])**(1 / (p - 1))
        move /= (move**p).sum(1)[:, None]**(1 / p)
        w = w + step * np.sign(grad) * move
        out.append(w.prod(0))
    return np.array(out).T


plt.rcParams.update({'font.size': 9, 'font.family': 'DejaVu Sans',
                     'axes.edgecolor': navy, 'text.color': navy,
                     'axes.labelcolor': navy, 'xtick.color': navy,
                     'ytick.color': navy})
fig, (left, right) = plt.subplots(1, 2, figsize=(7.2, 2.17),
                                  width_ratios=(1, 1.45))
cases = (((3, 6), teal, 'o', '-'), ((2, 4), rust, 's', (0, (5, 2))),
         ((6, 12), navy, '^', (0, (1, 1.3))))

left.fill([0, 1, 1, 0], [0, 0, 1, 1], color='#f3ece6', zorder=0)
left.plot([1, 1, 0], [0, 1, 1], color=navy, lw=1.2, ls=(0, (4, 3)),
          clip_on=False, zorder=3)
left.plot([0, 0.5], [0.5, 0], color=teal, lw=3.2, solid_capstyle='butt',
          zorder=2)
left.plot(0, 0, 'o', color=teal, ms=9, clip_on=False, zorder=4)
for p, color, mark, _ in cases:
    left.plot(1 / p[0], 1 / p[1], mark, color=color, ms=6.5, mec='white',
              mew=0.9, zorder=5)
left.text(0.3, 0.47, 'attained at 0 and on the line\n$1/p_1+1/p_2=1/2$',
          color=teal, fontsize=8.4, ha='left', va='center')
left.text(0.5, 0.79, 'missed unless all nonzero\nsingular values are equal\n(dashed edges excluded)',
          ha='center', va='center', fontsize=8.4)
left.set(xlim=(0, 1), ylim=(0, 1), xticks=(0, 0.5, 1), yticks=(0, 0.5, 1))
left.set_xticklabels(('0', '1/2', '1'))
left.set_yticklabels(('0', '1/2', '1'))
left.set_xlabel('$1/p_1$', labelpad=0)
left.set_ylabel('$1/p_2$', labelpad=1)
left.set_title('Which exponents attain the limit', fontsize=9.5,
               weight='bold', color=navy, pad=6)

for p, color, _, style in cases:
    x, y = path(p)
    right.plot(x, y, color=color, ls=style, lw=2.1, zorder=3,
               label=f'exponents {p[0]} and {p[1]}')
    print(p, 'largest gap to the segment', np.abs(y - x / 2).max())
right.plot([0, 2], [0, 0], color='0.45', lw=2, ls=(0, (4, 1.5, 1, 1.5)),
           clip_on=False, zorder=3, label='3 and 6, start at threshold')
right.plot(2, 0, 'X', color='0.35', ms=8, clip_on=False, zorder=5)
right.plot(2, 1, '*', color=navy, ms=13, clip_on=False, zorder=5)
right.annotate('target', (2, 1), (2, 9), textcoords='offset points',
               ha='center', va='bottom')
right.annotate('stalls', (2, 0), (0, 8), textcoords='offset points',
               ha='center')
right.set(xlim=(0, 2.08), ylim=(0, 1.72), xticks=(0, 1, 2), yticks=(0, 0.5, 1))
right.set_xlabel('first singular direction of the product', labelpad=2)
right.set_ylabel('second direction', labelpad=2)
right.legend(frameon=False, loc='upper left', fontsize=8.2, handlelength=2.3,
             borderaxespad=0.1, ncols=2, columnspacing=1.0)
right.set_title('Paths of the product from small starts', fontsize=9.5,
                weight='bold', color=navy, pad=6)
for ax in (left, right):
    ax.spines[['top', 'right']].set_visible(False)
fig.subplots_adjust(0.075, 0.19, 0.985, 0.875, wspace=0.2)
fig.savefig(Path(__file__).with_name('paths.png'), dpi=360)

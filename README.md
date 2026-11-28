# Log-concavity of the Möbius and h-polynomial difference for disjoint unions of cliques

For every finite disjoint union G of cliques, the ordinary coefficient sequence of $D_G=(-1)^{|V|-s}\mu_G-h_{\mathcal P_G}$ is log-concave, where $s$ is the number of components. $D_G=0$ exactly when every component has at most two vertices. Otherwise every coefficient in the degree range is positive, and equality in an interior log-concavity inequality occurs exactly for a triangle with isolated vertices, at index one. Its polynomial is $1+t+t^2$.

The Möbius polynomial sums the weighted-bond-poset Möbius function over its maximal elements, graded by total weight. The graph associahedron is the Minkowski sum of the coordinate simplices indexed by nonempty connected induced vertex subsets of that same graph. Its h-polynomial counts nonempty faces by dimension in the shifted basis $(t-1)^j$. For complete component orders $m_i$, the coefficient comparison is between $\prod_i\prod_{1\le j<m_i}(m_i-j+jt)$ and $\prod_i A_{m_i}(t)$, with $A_m$ the ordinary Eulerian polynomial. An insertion estimate controls the larger factors; integer checks provide four single-factor inequalities, two product inequalities and the margins of eight short cores.

The original paper proves positive unimodality on a single nondegenerate clique. The classification of zeros specializes earlier forest results. The new mathematical assertion is log-concavity for arbitrarily many clique components and its exact interior equality condition. [Original Conjecture 4.16](https://arxiv.org/html/2608.08692v2#S4) · [Prior work](PRIOR-ART.md)

~~~sh
python3 -IBu paper/verify-certificates.py
python3 -IBu paper/reproduce.py
python3 -IBu formal/verify-graph.py
~~~

Python 3 runs the certificate. The named PDF uses TeX Live 2026. The Lean 4.33.1 project locks its Mathlib dependencies. Bowen Zuo, East China University of Science and Technology, is the sole author of the tagged releases and takes responsibility for them. ChatGPT assisted with derivation, verification, formalization and drafting. Version 1.0.0 candidate, 26 November 2026. [Paper](paper/main.pdf) · [TeX source](paper/arxiv-source.zip) · [Software and manuscript rights](LICENSE-SCOPE.md)

## Authorship

The tagged release v1.0.0 lists Bowen Zuo as sole author. It remains unchanged and may be cited as it is. The manuscript prepared for journal submission lists Bowen Zuo and Xiaojuan Luo as authors and identifies Xiaojuan Luo as the corresponding author. Both authors are affiliated with East China University of Science and Technology.

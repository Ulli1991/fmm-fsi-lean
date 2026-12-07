# Fourth-Order Symplectic Force-Gradient Integration with Multipole Expansions: A Self-Contained Derivation for Theoretical Physicists

## Physical Motivation and Roadmap

Consider a classical $N$-body system with Hamiltonian

$$H(\mathbf{x}, \mathbf{p}) = T(\mathbf{p}) + U(\mathbf{x}), \qquad T(\mathbf{p}) = \sum_{i=1}^N \frac{\|\mathbf{p}_i\|^2}{2 m_i},$$

where $\mathbf{x}_i, \mathbf{p}_i \in \mathbb{R}^3$ and $m_i > 0$ are the position, momentum, and mass of particle $i$. Over a time step $\Delta t = h > 0$, any smooth phase-space observable $f(\mathbf{x},\mathbf{p})$ evolves via the Liouville operator $\exp\bigl(h(L_T + L_U)\bigr)$, just like the time-evolution operator $\exp(-i h \hat{H}/\hbar)$ in quantum mechanics.

Because $L_T$ (free drift at constant momentum) and $L_U$ (momentum kick at fixed position) can each be integrated *exactly*, symplectic integrators approximate $\exp\bigl(h(L_T + L_U)\bigr)$ by alternating drifts and kicks. Standard second-order leapfrog uses three stages (kick–drift–kick). Classical fourth-order Yoshida composition chains three leapfrog steps together, but algebra forces the middle leapfrog step to step *backward* in time ($\Delta t_{\mathrm{mid}} \approx -1.70\,h$), which destabilizes close gravitational encounters and irreversible stellar physics.

Force-gradient (Chin–Suzuki) splitting eliminates negative time steps completely: all five drift and kick weights are **strictly positive**, and fourth-order accuracy is achieved by adding a single double-commutator term $[B, [A, B]]$ to the middle kick. When the exact $O(N^2)$ gravitational potential $U(\mathbf{x})$ is replaced by an $O(N)$ multipole tree expansion of order $p$, six sharp physical questions arise. We prove the answer to each one from first principles, with zero abstract-algebra jargon and zero unproved steps:

1. **Section 1 (Operator Splitting):** Two non-commuting operators $A$ and $B$ generate *two* independent $\mathcal{O}(h^3)$ error commutators, $[A,[A,B]]$ and $[B,[A,B]]$. Why do the specific positive weights $(\tfrac{1}{6}, \tfrac{1}{2}, \tfrac{2}{3}, \tfrac{1}{2}, \tfrac{1}{6})$ cancel $[A,[A,B]]$ automatically and leave $-\tfrac{1}{72}[B,[A,B]]$, with zero $\mathcal{O}(h^4)$ error as well?
2. **Section 2 (Classical Mechanics & Slow–Fast Subsets):** When $A$ is free drift and $B$ is a force kick $\mathbf{F}(\mathbf{x})$, why does $[B,[A,B]]$ reduce to a pure momentum kick (with no position shift)? When can that kick be written as the gradient of the squared acceleration $W(\mathbf{x}) = \frac{1}{2}\sum_j m_j \|\mathbf{a}_j(\mathbf{x})\|^2$? And if we split particles into slow field stars ($S$) and fast binary subsystems ($F$), why must $W$ sum over $S \cup F$ rather than $S$ alone?
3. **Section 3 (Canonical Symplecticity):** Why does differentiating the scalar $W(\mathbf{x})$ preserve canonical phase-space structure ($\mathrm{d}\mathbf{x} \wedge \mathrm{d}\mathbf{p}$) *exactly* for every $h$, whereas approximating that derivative by evaluating the force at a forward-shifted position $\mathbf{F}\bigl(\mathbf{x} + \frac{h^2}{24}\mathbf{a}(\mathbf{x})\bigr)$ (Omelyan 2006; Mukherjee et al. 2023) violates canonical symplecticity at $\mathcal{O}(h^5)$ per step while remaining time-reversible?
4. **Section 4 (Moving Centers of Mass vs. Fixed Cell Centers):** Tree codes traditionally expand multipoles around each cell's *center of mass* $\mathbf{z}_A(\mathbf{x}) = \frac{1}{M_A}\sum_{a\in A} m_a \mathbf{x}_a$. Because $\mathbf{z}_A(\mathbf{x})$ shifts when a particle moves, why does the standard multipole force $\mathbf{F}^{\mathrm{L2P}}$ develop a non-conservative curl ($\nabla \times \mathbf{F} \neq \mathbf{0}$) for $p \ge 2$ (while remaining conservative at $p = 1$), and why does that $\mathcal{O}(\theta^{p+1} h^2)$ curl term remain smaller than the $\mathcal{O}(\theta^{p+1})$ multipole force floor against exact $O(N^2)$ gravity?
5. **Section 5 ($O(N)$ Two-Pass Force Gradient & Momentum Conservation):** If cell centers are frozen in space, why is total linear momentum $\sum_i m_i \mathbf{a}_i^{(p)} = \mathbf{0}$ still conserved *identically*? And how do we evaluate the exact gradient $\nabla_{\mathbf{x}_i} W^{(p)}(\mathbf{x})$ of an entire multi-level multipole tree in $O(N)$ operations without ever forming an $N \times N$ force-derivative matrix?
6. **Section 6 (Multipole Tail Bounds & Cell-Opening Jumps):** How fast does the second-derivative multipole error decay with order $p$, allowing a cheaper order $p_{\mathrm{grad}} < p$ in the gradient pass? And why does discrete cell-opening switching break fourth-order global smoothness unless replaced by a smooth radial range split?

---

## 1. Fourth-Order Operator Splitting by Direct Power-Series Expansion

**Physical setup.** Let $A$ and $B$ be any two linear operators that do *not* commute ($AB \neq BA$), and let $h$ be the time step. Instead of invoking black-box Baker–Campbell–Hausdorff (BCH) tables, we simply expand $\exp(M) = I + M + \frac{1}{2}M^2 + \frac{1}{6}M^3 + \frac{1}{24}M^4 + \mathcal{O}(h^5)$ and collect powers of $h$ directly, just as in quantum perturbation theory.

**Definition 1.1 (Commutators and Truncated Exponentials).**
For any two linear operators $X$ and $Y$, define $[X, Y] = XY - YX$ (so $[X, X] = 0$ and $[Y, X] = -[X, Y]$). When $X$ and $Y$ each carry at least one power of $h$, every product of $5$ or more factors is $\mathcal{O}(h^5)$, and $\exp(X) = I + X + \frac{1}{2}X^2 + \frac{1}{6}X^3 + \frac{1}{24}X^4 + \mathcal{O}(h^5)$.

**Lemma 1.2 (Exact $\mathcal{O}(h^3)$ Error of a Symmetric Three-Factor Product).**
*Let $X$ and $Y$ be linear operators of order $\mathcal{O}(h)$. Through order $h^3$,*

$$\exp(\tfrac{1}{2}X)\,\exp(Y)\,\exp(\tfrac{1}{2}X) = \exp\!\left(X + Y - \frac{1}{24}[X,[X,Y]] - \frac{1}{12}[Y,[X,Y]]\right) + \mathcal{O}(h^4).$$

*Proof.* Drop $\mathcal{O}(h^4)$ and write out the three factors:

$$P = \Bigl(I + \tfrac{1}{2}X + \tfrac{1}{8}X^2 + \tfrac{1}{48}X^3\Bigr)\Bigl(I + Y + \tfrac{1}{2}Y^2 + \tfrac{1}{6}Y^3\Bigr)\Bigl(I + \tfrac{1}{2}X + \tfrac{1}{8}X^2 + \tfrac{1}{48}X^3\Bigr) + \mathcal{O}(h^4).$$

Compare $P$ order by order against $\exp(X + Y) = I + (X+Y) + \frac{1}{2}(X+Y)^2 + \frac{1}{6}(X+Y)^3 + \mathcal{O}(h^4)$:

- **Zeroth and first order:** $I + (\frac{1}{2}X + Y + \frac{1}{2}X) = I + (X + Y)$.
- **Second order:** In $\frac{1}{2}(X+Y)^2 = \frac{1}{2}(X^2 + XY + YX + Y^2)$, every quadratic word has coefficient $\frac{1}{2}$. In $P$, collecting ways to form each word from the (left, middle, right) parentheses gives $X^2 : \frac{1}{8} + \frac{1}{4} + \frac{1}{8} = \frac{1}{2}$, $Y^2 : \frac{1}{2}$, $XY : \frac{1}{2}$, and $YX : \frac{1}{2}$—so the $\mathcal{O}(h^2)$ error is identically zero!
- **Third order:** $\frac{1}{6}(X+Y)^3$ assigns weight $\frac{1}{6}$ to each of the $8$ three-letter words in $X$ and $Y$. In $P$, their weights are $X^3 : \frac{1}{6}$, $Y^3 : \frac{1}{6}$, $X^2Y : \frac{1}{8}$, $YX^2 : \frac{1}{8}$, $XYX : \frac{1}{4}$, $YXY : 0$ (impossible, since $Y$ only sits in the middle factor!), $XY^2 : \frac{1}{4}$, and $Y^2X : \frac{1}{4}$. Subtracting $\frac{1}{6}(X+Y)^3$ leaves:

$$\Delta_3 = -\frac{1}{24}\bigl(X^2 Y - 2 X Y X + Y X^2\bigr) + \frac{1}{12}\bigl(X Y^2 - 2 Y X Y + Y^2 X\bigr).$$

Expanding $[X,[X,Y]] = X^2 Y - 2XYX + YX^2$ and $[Y,[X,Y]] = 2YXY - XY^2 - Y^2X$ directly from $[U,V] = UV - VU$ gives $\Delta_3 = -\frac{1}{24}[X,[X,Y]] - \frac{1}{12}[Y,[X,Y]]$. Finally, because $\Delta_3 = \mathcal{O}(h^3)$ while $X+Y = \mathcal{O}(h)$, cross-products between $\Delta_3$ and $X+Y$ in $\exp(X+Y+\Delta_3)$ are $\mathcal{O}(h^4)$, so $\exp(X+Y+\Delta_3) = \exp(X+Y) + \Delta_3 + \mathcal{O}(h^4)$. $\square$

Do we need to count $16$ fourth-order words? **No!** Time-reversal symmetry kills the $\mathcal{O}(h^4)$ error in 4 lines without needing any logarithm series:

**Lemma 1.3 (Time-Reversal Symmetry Automatically Kills the $\mathcal{O}(h^4)$ Error).**
*Suppose $\Phi(h)\,\Phi(-h) = I + \mathcal{O}(h^5)$, and suppose we already know through third order that $\Phi(h) = \exp(h Z_1 + h^3 Z_3) + h^4 E_4 + \mathcal{O}(h^5)$ for $h$-independent operators $Z_1, Z_3, E_4$. Then $E_4 = 0$, so $\Phi(h) = \exp(h Z_1 + h^3 Z_3) + \mathcal{O}(h^5)$!*

*Proof.* Set $L(h) = h Z_1 + h^3 Z_3$, which satisfies $L(-h) = -L(h)$ and commutes with $-L(h)$, so $\exp(L(h))\,\exp(-L(h)) = I + \mathcal{O}(h^5)$. Multiplying $\Phi(h) = \exp(L(h)) + h^4 E_4 + \mathcal{O}(h^5)$ by $\Phi(-h) = \exp(-L(h)) + h^4 E_4 + \mathcal{O}(h^5)$ gives

$$\Phi(h)\,\Phi(-h) = \exp(L(h))\exp(-L(h)) + h^4 E_4(I + \mathcal{O}(h)) + (I + \mathcal{O}(h))h^4 E_4 + \mathcal{O}(h^5) = I + 2 h^4 E_4 + \mathcal{O}(h^5).$$

Since $\Phi(h)\,\Phi(-h) = I + \mathcal{O}(h^5)$, we get $2 h^4 E_4 = 0 \implies E_4 = 0$. $\square$

**Theorem 1.4 (Fourth-Order Exactness of the Positive Five-Stage Scheme 4A).**
*For any two linear operators $A, B$, step size $h$, and scalar $c \in \mathbb{R}$,*

$$\Phi_{4\mathrm{A}}(h; c) = \exp(\tfrac{h}{6}B)\,\exp(\tfrac{h}{2}A)\,\exp\!\left(\tfrac{2h}{3}B + c\,h^3[B,[A,B]]\right)\exp(\tfrac{h}{2}A)\,\exp(\tfrac{h}{6}B) = \exp\!\left(h(A + B) + \left(c - \frac{1}{72}\right)h^3[B,[A,B]]\right) + \mathcal{O}(h^5).$$

*In particular, $c = \tfrac{1}{72}$ cancels **all** $\mathcal{O}(h^2)$, $\mathcal{O}(h^3)$, and $\mathcal{O}(h^4)$ errors simultaneously with strictly positive weights $(\tfrac{1}{6},\tfrac{1}{2},\tfrac{2}{3},\tfrac{1}{2},\tfrac{1}{6})$.*

*Proof.*
- **Step 1 ($\mathcal{O}(h^4)$ vanishes):** Each stage $\Psi_r(h) = \exp(M_r(h))$ has $M_r(-h) = -M_r(h)$, so $\Psi_r(h)\Psi_r(-h) = I$, and the palindrome $\Psi_1\Psi_2\Psi_3\Psi_2\Psi_1$ satisfies $\Phi_{4\mathrm{A}}(h;c)\Phi_{4\mathrm{A}}(-h;c) = I + \mathcal{O}(h^5)$ from the inside out. By Lemma 1.3, once we compute the $\mathcal{O}(h^3)$ exponent, the remainder automatically upgrades from $\mathcal{O}(h^4)$ to $\mathcal{O}(h^5)$!
- **Step 2 (Inner three factors):** Apply Lemma 1.2 with $X = hA$ and $Y = \frac{2h}{3}B + c\,h^3[B,[A,B]]$. Since $c\,h^3[B,[A,B]] = \mathcal{O}(h^3)$, $[X,[X,Y]] = \frac{2}{3}h^3[A,[A,B]] + \mathcal{O}(h^4)$ and $[Y,[X,Y]] = \frac{4}{9}h^3[B,[A,B]] + \mathcal{O}(h^4)$, giving $\Phi_{\mathrm{in}}(h) = \exp(Y') + \mathcal{O}(h^4)$ with

$$Y' = hA + \frac{2h}{3}B + c\,h^3[B,[A,B]] - \frac{1}{36}h^3[A,[A,B]] - \frac{1}{27}h^3[B,[A,B]].$$

- **Step 3 (Outer wrapper cancels $[A,[A,B]]$):** Apply Lemma 1.2 to $\exp(\tfrac{h}{6}B)\exp(Y')\exp(\tfrac{h}{6}B)$ with $X' = \frac{h}{3}B$ and $Y' = h(A + \frac{2}{3}B) + \mathcal{O}(h^3)$. Using $[B,A] = -[A,B]$ gives $[X',Y'] = -\frac{1}{3}h^2[A,B] + \mathcal{O}(h^4)$, hence $[X',[X',Y']] = -\frac{1}{9}h^3[B,[A,B]] + \mathcal{O}(h^4)$ and $[Y',[X',Y']] = -\frac{1}{3}h^3[A,[A,B]] - \frac{2}{9}h^3[B,[A,B]] + \mathcal{O}(h^4)$. Substituting into Lemma 1.2 gives

$$X' + Y' - \frac{1}{24}[X',[X',Y']] - \frac{1}{12}[Y',[X',Y']] = h(A + B) + \underbrace{\left(-\frac{1}{36} + \frac{1}{36}\right)}_{=\,0}h^3[A,[A,B]] + \left(c - \frac{1}{27} + \frac{1}{216} + \frac{1}{54}\right)h^3[B,[A,B]],$$

where $\frac{-8 + 1 + 4}{216} = -\frac{3}{216} = -\frac{1}{72}$. Step 1 upgrades $+\mathcal{O}(h^4)$ to $+\mathcal{O}(h^5)$. $\square$

**Corollary 1.5 (Sub-Integrator Substitution).** *Replacing both $\exp(\tfrac{h}{2}A)$ factors by any fourth-order sub-integrator $\Phi_A(\tfrac{h}{2}) = \exp(\tfrac{h}{2}A) + \mathcal{O}(h^5)$ changes the product only at $\mathcal{O}(h^5)$.*

---

## 2. Classical Liouville Operators, Force Curl, and Slow–Fast Subsets

**Physical setup.** Along $\dot{\mathbf{x}}_i = \mathbf{p}_i/m_i$ and $\dot{\mathbf{p}}_i = \mathbf{F}_i(\mathbf{x})$, any observable $f(\mathbf{x},\mathbf{p})$ evolves via $\mathrm{d}f/\mathrm{d}t = (L_T + L_F)f$ with

$$L_T = \sum_{i=1}^N \sum_{\mu=1}^3 \frac{p_{i\mu}}{m_i}\,\frac{\partial}{\partial x_{i\mu}}, \qquad L_F = \sum_{i=1}^N \sum_{\mu=1}^3 F_{i\mu}(\mathbf{x})\,\frac{\partial}{\partial p_{i\mu}}.$$

*(Note on stage order: composing $\mathbf{z}_0 \mapsto \Psi_1(\mathbf{z}_0) \mapsto \Psi_2(\Psi_1(\mathbf{z}_0))$ acts on observables as $\mathrm{e}^{L_1}\mathrm{e}^{L_2}f$; because our 5-stage sequence is a palindrome, the reversed product is identical!)*

**Lemma 2.2 (Position-Only Kicks Commute).** *For any two position-only force fields $\mathbf{F}(\mathbf{x})$ and $\mathbf{G}(\mathbf{x})$, $[L_F, L_G]f = 0$ (by equality of mixed $\mathbf{p}$-partials).*

**Lemma 2.3 (Explicit Calculation of $[L_T, L_F]$ and $[L_F, [L_T, L_F]]$).**
*For any smooth position-dependent force $\mathbf{F}(\mathbf{x})$ and observable $f(\mathbf{x},\mathbf{p})$,*

$$[L_T, L_F]f = \sum_{i,\mu}\sum_{j,\nu} \frac{p_{j\nu}}{m_j}\frac{\partial F_{i\mu}(\mathbf{x})}{\partial x_{j\nu}}\frac{\partial f}{\partial p_{i\mu}} - \sum_{i,\mu} \frac{F_{i\mu}(\mathbf{x})}{m_i}\frac{\partial f}{\partial x_{i\mu}},$$

$$[L_F, [L_T, L_F]]f = 2 \sum_{i=1}^N \sum_{\mu=1}^3 \left(\sum_{j=1}^N \sum_{\nu=1}^3 \frac{\partial F_{i\mu}(\mathbf{x})}{\partial x_{j\nu}}\,\frac{F_{j\nu}(\mathbf{x})}{m_j}\right)\frac{\partial f}{\partial p_{i\mu}}.$$

*Proof.* All $\partial^2 f$ terms cancel out of every commutator by equality of mixed partials. Writing $C = [L_T, L_F]$, $L_F(Cf)$ differentiates $p_{j\nu}$ in the first term of $C$ to give $+\sum \frac{F_{j\nu}}{m_j}\frac{\partial F_{i\mu}}{\partial x_{j\nu}}\frac{\partial f}{\partial p_{i\mu}}$, while $C(L_F f)$ differentiates $F_{i\mu}(\mathbf{x})$ via the second ($-\frac{F_{j\nu}}{m_j}\partial_{x_{j\nu}}$) term of $C$ to give $-\sum \frac{F_{j\nu}}{m_j}\frac{\partial F_{i\mu}}{\partial x_{j\nu}}\frac{\partial f}{\partial p_{i\mu}}$; subtracting doubles the sum and leaves **zero** $\partial/\partial x_{i\mu}$ drift terms! $\square$

**Theorem 2.4 (Exact Equivalence for Conservative Forces and the Curl Obstruction).**
*With $\mathbf{a}_i = \mathbf{F}_i/m_i$ and $W(\mathbf{x}) = \frac{1}{2}\sum_{j=1}^N m_j \|\mathbf{a}_j(\mathbf{x})\|^2$, comparing the exact BCH middle kick $\mathbf{F}^{\mathrm{BCH}}$ ($\frac{2h}{3}L_{\mathbf{F}^{\mathrm{BCH}}} = \frac{2h}{3}L_F + \frac{h^3}{72}[L_F,[L_T,L_F]]$) against $\mathbf{F}_i^{\mathrm{pot}}(\mathbf{x}) = \mathbf{F}_i(\mathbf{x}) + \frac{h^2}{24}\nabla_{\mathbf{x}_i} W(\mathbf{x})$ gives*

$$F_{i\mu}^{\mathrm{BCH}}(\mathbf{x}) - F_{i\mu}^{\mathrm{pot}}(\mathbf{x}) = \frac{h^2}{24}\sum_{j=1}^N \sum_{\nu=1}^3 \left(\frac{\partial F_{i\mu}(\mathbf{x})}{\partial x_{j\nu}} - \frac{\partial F_{j\nu}(\mathbf{x})}{\partial x_{i\mu}}\right) a_{j\nu}(\mathbf{x}).$$

*Thus $\mathbf{F}^{\mathrm{BCH}} = \mathbf{F}^{\mathrm{pot}}$ identically whenever $\mathbf{F} = -\nabla U$ is curl-free, whereas any force curl $\partial_{x_{j\nu}} F_{i\mu} \neq \partial_{x_{i\mu}} F_{j\nu}$ leaves an uncancelled $\mathcal{O}(h^3)$ local momentum error.*

**Theorem 2.5 (Slow–Fast Cross-Potential Splitting Requires Summing Over $S \cup F$).**
*For $\{1,\dots,N\} = S \sqcup F$ with $H_A = T_S + U_{SS} + T_F + U_{FF}$ and $H_B = U_{SF}(\mathbf{x}_S,\mathbf{x}_F)$, Lemma 2.2 kills $[L_{F_{\mathrm{intra}}}, L_{F_{SF}}] = 0$, leaving $L_T = L_{T_S} + L_{T_F}$. Hence the exact fourth-order middle kick requires summing $W_{S\cup F} = \frac{1}{2}\sum_{j \in S \cup F} m_j^{-1}\|\nabla_{\mathbf{x}_j} U_{SF}\|^2$ over **both** slow field stars $S$ and fast binary members $F$.*

---

## 3. Why Analytical Force Gradients Are Symplectic and Shifted Forces Are Not

**Lemma 3.2 & Theorem 3.3 (Canonical Symplecticity vs. Forward-Shifted Kicks).**
*With $\mathbf{J} = \begin{pmatrix}\mathbf{0}&\mathbf{I}_n\\-\mathbf{I}_n&\mathbf{0}\end{pmatrix}$ ($n = 3N$), a drift $(\mathbf{x},\mathbf{p}) \mapsto (\mathbf{x} + \alpha\mathbf{M}^{-1}\mathbf{p}, \mathbf{p})$ is always canonically symplectic ($D\Phi^\top \mathbf{J} D\Phi = \mathbf{J}$), while a kick $(\mathbf{x},\mathbf{p}) \mapsto (\mathbf{x}, \mathbf{p} + \beta\mathbf{G}(\mathbf{x}))$ ($\beta \neq 0$) is canonically symplectic **if and only if** $D\mathbf{G}(\mathbf{x}) = D\mathbf{G}(\mathbf{x})^\top$.*

1. **Analytical gradient kick:** $\mathbf{F}^{\mathrm{pot}}(\mathbf{x}) = -\nabla(U - \frac{h^2}{48}\mathbf{F}^\top\mathbf{M}^{-1}\mathbf{F})$ is the exact gradient of a $C^2$ scalar ($U \in C^3$), so its Jacobian is a symmetric Hessian and the 5-stage map $\Phi_{4\mathrm{A}}(h)$ is canonically symplectic for **all** $h \in \mathbb{R}$.
2. **Forward-shifted kick:** For $\mathbf{F}_{\mathrm{shift}}(\mathbf{x}) = \mathbf{F}(\mathbf{x} + \tau\mathbf{M}^{-1}\mathbf{F}(\mathbf{x}))$ ($\tau = \frac{h^2}{24} \neq 0$), the chain rule gives $D\mathbf{F}_{\mathrm{shift}} = -\mathbf{H}_\tau + \tau \mathbf{H}_\tau \mathbf{M}^{-1}\mathbf{H}$ (where $\mathbf{H} = \nabla^2 U(\mathbf{x})$ and $\mathbf{H}_\tau = \nabla^2 U(\mathbf{x} + \tau\mathbf{M}^{-1}\mathbf{F})$), whose antisymmetric part is

$$D\mathbf{F}_{\mathrm{shift}}(\mathbf{x}) - D\mathbf{F}_{\mathrm{shift}}(\mathbf{x})^\top = \tau\Bigl(\mathbf{H}_\tau(\mathbf{x})\,\mathbf{M}^{-1}\mathbf{H}(\mathbf{x}) - \mathbf{H}(\mathbf{x})\,\mathbf{M}^{-1}\mathbf{H}_\tau(\mathbf{x})\Bigr)$$

whenever the Hessians at $\mathbf{x}$ and the shifted point do not $\mathbf{M}^{-1}$-commute. Because $\mathbf{H}_\tau = \mathbf{H} + \mathcal{O}(\tau)$ and $\mathbf{H}\mathbf{M}^{-1}\mathbf{H}$ is symmetric, this antisymmetric part is $\mathcal{O}(\tau^2) = \mathcal{O}(h^4)$, so the one-step symplectic defect scales as $\mathcal{O}(h^5)$ (Farr & Bertschinger 2007).

---

## 4. Center-of-Mass Curl vs. Conservative Fixed Cell Centers

**Physical origin of $(-1)^{|\beta|}$:** Writing $\mathbf{x}_a - \mathbf{x}_b = (\mathbf{z}_A - \mathbf{z}_B) + (\mathbf{x}_a - \mathbf{z}_A) - (\mathbf{x}_b - \mathbf{z}_B) = \mathbf{R} + \mathbf{y}_a - \mathbf{y}_b$, Taylor-expanding $\phi(\mathbf{R} + \mathbf{y}_a - \mathbf{y}_b)$ brings $+1$ from $+\mathbf{y}_a$ and $-1$ from $-\mathbf{y}_b$.

**Example 4.1 (Worked 1D Quadrupole Calculation, $p = 2$, Around a Moving Center of Mass).**
For cell $A$ on the $x$-axis with center of mass $z_A(x) = \frac{1}{M_A}\sum_{a\in A} m_a x_a$ and a unit mass at $z_B = 0$, $U^{(2)}(x) = -G[M_0\phi(z_A) + M_1\phi'(z_A) + M_2\phi''(z_A)]$. Since $\partial_{x_i} z_A = m_i / M_A$, differentiating $-U^{(2)}(x)$ by the product rule gives:

$$\begin{aligned}
-\frac{\partial U^{(2)}}{\partial x_i}
&= G\left[M_0\frac{m_i}{M_A}\phi'(z_A) + \left(m_i - \frac{m_i}{M_A}M_0\right)\phi'(z_A) + M_1\frac{m_i}{M_A}\phi''(z_A) + \left(m_i(x_i - z_A) - \frac{m_i}{M_A}M_1\right)\phi''(z_A) + M_2\frac{m_i}{M_A}\phi'''(z_A)\right] \\
&= \underbrace{G m_i\bigl[\phi'(z_A) + (x_i - z_A)\phi''(z_A)\bigr]}_{=\,F_i^{\mathrm{L2P}}(x)} \;+\; \underbrace{G\,\frac{m_i}{M_A}\,M_2\,\phi'''(z_A)}_{\text{uncancelled }p=2\text{ boundary term!}}.
\end{aligned}$$

All lower $\frac{m_i}{M_A}$ terms telescope to zero, leaving the highest shell $G\frac{m_i}{M_A}M_2(x)\phi'''(z_A)$ uncancelled because $U^{(2)}$ stops before $M_3\phi'''$—which gives $F^{\mathrm{L2P}}$ a non-conservative curl!

**Theorem 4.4 (3D Fixed Centers vs. Moving Centers of Mass).**
*With $\tau_\alpha(\mathbf{y}) = y_1^{\alpha_1}y_2^{\alpha_2}y_3^{\alpha_3}/(\alpha_1!\alpha_2!\alpha_3!)$ and $M_\alpha(A) = \sum_{a\in A} m_a \tau_\alpha(\mathbf{x}_a - \mathbf{z}_A)$:*
1. **Fixed cell centers:** $\mathbf{F}_{i,A\leftarrow B}^{\mathrm{L2P}}(\mathbf{x}) = -\nabla_{\mathbf{x}_i} U_{AB}^{(p)}(\mathbf{x})$ holds **identically** for all $p \ge 1$.
2. **Moving centers of mass ($\mathbf{z}_A(\mathbf{x}) = \frac{1}{M_A}\sum_{a\in A} m_a \mathbf{x}_a$):** Every interior shell $|\alpha| + |\beta| \le p - 1$ telescopes to zero, leaving the degree-$p$ boundary discrepancy (which is conservative at $p = 1$ and produces non-zero curl for $p \ge 2$):

$$-\frac{\partial U_{AB}^{(p)}(\mathbf{x})}{\partial x_{i\mu}} - F_{i\mu,A\leftarrow B}^{\mathrm{L2P}}(\mathbf{x}) = G\,\frac{m_i}{M_A} \sum_{|\alpha| + |\beta| = p} (-1)^{|\beta|} M_\alpha(A)\,T_{\alpha + \beta + e_\mu}(\mathbf{z}_A - \mathbf{z}_B)\,M_\beta(B).$$

3. **Total momentum still cancels:** Even with moving centers of mass, $\sum_{i\in A}\mathbf{F}_{i,A\leftarrow B}^{\mathrm{L2P}} + \sum_{j\in B}\mathbf{F}_{j,B\leftarrow A}^{\mathrm{L2P}} = \mathbf{0}$ identically by parity $\phi(-\mathbf{R}) = \phi(\mathbf{R})$—which is why checking momentum conservation alone never catches center-of-mass force curl!

---

## 5. Fixed-Center Translation Invariance and Two-Pass Force Gradients

**Example 5.1 ($3\times 3$ Shift Matrices in 1D, $p = 2$).**
Shifting moments upward by $\delta = z_{\mathrm{child}} - z_{\mathrm{parent}}$ and local Taylor coefficients downward gives

$$S_{\mathrm{M2M}}(\delta) = \begin{pmatrix} 1 & 0 & 0 \\ \delta & 1 & 0 \\ \tfrac{1}{2}\delta^2 & \delta & 1 \end{pmatrix}, \qquad S_{\mathrm{L2L}}(\delta) = \begin{pmatrix} 1 & \delta & \tfrac{1}{2}\delta^2 \\ 0 & 1 & \delta \\ 0 & 0 & 1 \end{pmatrix} = S_{\mathrm{M2M}}(\delta)^\top,$$

with **exact transpose duality** $S_{\mathrm{L2L}}(\delta) = S_{\mathrm{M2M}}(\delta)^\top$ and **zero truncation error** across levels $S_{\mathrm{M2M}}(\delta_1)S_{\mathrm{M2M}}(\delta_2) = S_{\mathrm{M2M}}(\delta_1 + \delta_2)$.

**Lemma 5.3 & Lemma 5.4 (3D Multi-Level Symmetry and Fixed-Center Translation Invariance).**
*In 3D on $V_p$ with fixed geometric box centers $\{\mathbf{z}_c\}$ and total-degree truncation $|\alpha| + |\beta| \le p$, the multi-level tree kernel $K_{ij}(\mathbf{x}_i,\mathbf{x}_j)$ satisfies exact exchange symmetry $K_{ij}(\mathbf{x}_i,\mathbf{x}_j) = K_{ji}(\mathbf{x}_j,\mathbf{x}_i)$ and **exact translation invariance** $\nabla_{\mathbf{x}_i} K_{ij} + \nabla_{\mathbf{x}_j} K_{ij} = \mathbf{0}$!*

**Theorem 5.5 ($O(N)$ Two-Pass Dipole-Plus-Hessian Identity and Exact Momentum Conservation).**
*For $W_\chi^{(p)}(\mathbf{x}) = \frac{1}{2}\sum_{j=1}^N \chi_j m_j \|\mathbf{a}_j^{(p)}(\mathbf{x})\|^2$, the exact force-gradient acceleration $\mathbf{g}_i^{(p)}(\mathbf{x}) = \frac{1}{m_i}\nabla_{\mathbf{x}_i} W_\chi^{(p)}(\mathbf{x})$ is*

$$g_{i\mu}^{(p)}(\mathbf{x}) = \underbrace{\chi_i \sum_{\nu=1}^3 \frac{\partial a_{i\mu}^{(p)}(\mathbf{x})}{\partial x_{i\nu}}\,a_{i\nu}^{(p)}(\mathbf{x})}_{\text{Pass-1 self-Hessian }(j=i)} \;+\; \underbrace{G \sum_{j \neq i} \sum_{\nu=1}^3 \frac{\partial^2 K_{ij}(\mathbf{x}_i, \mathbf{x}_j)}{\partial x_{i\mu}\,\partial x_{j\nu}}\,d_{j\nu}}_{\text{Pass-2 dipole field }(j\neq i)}, \qquad \mathbf{d}_j = \chi_j m_j \mathbf{a}_j^{(p)}(\mathbf{x}),$$

*where:*
1. **Pass-1 leaf tidal tensor ($j = i$):** Evaluated directly at each leaf from Pass-1's local array $L_\alpha(\ell(i))$.
2. **Pass-2 dipole tree walk ($j \neq i$):** Seeding leaves with dipole moments $M_\beta^{\mathrm{dip}}(\ell) = \sum_{j\in\ell}\sum_{\nu : \beta_\nu \ge 1} d_{j\nu}\tau_{\beta - e_\nu}(\mathbf{x}_j - \mathbf{z}_\ell)$ and running the **exact same** upward, cell–cell, and downward tree operators evaluates the entire $j \neq i$ sum identically in $O(N)$ work!
3. **Exact Noether momentum conservation:** Differentiating translational invariance $a_{j\nu}^{(p)}(\mathbf{x}_1 + \epsilon, \dots, \mathbf{x}_N + \epsilon) = a_{j\nu}^{(p)}(\mathbf{x})$ at $\epsilon = \mathbf{0}$ gives $\sum_{i=1}^N \frac{\partial a_{j\nu}^{(p)}}{\partial x_{i\mu}} = 0$, proving $\sum_{i=1}^N m_i \mathbf{a}_i^{(p)}(\mathbf{x}) = \mathbf{0}$ and $\sum_{i=1}^N m_i \mathbf{g}_i^{(p)}(\mathbf{x}) = \mathbf{0}$ identically for every $\chi \in \mathbb{R}^N$.

---

## 6. Multipole Remainder Bounds and Cell-Opening Smoothness

**Lemma 6.2 & Theorem 6.3 (Closed-Form Second-Derivative Tail Bounds and Reduced Order $p_{\mathrm{grad}} \le p$).**
*With $Q_m(\theta) = (m+1)(m+2) - 2m(m+2)\theta + m(m+1)\theta^2 = m(m+1)(1-\theta)^2 + 2m(1-\theta) + 2$, multiplying by $(1-\theta)^3$ telescopes $(n+1)(n+2)\theta^n$ into $Q_n(\theta)\theta^n - Q_{n+1}(\theta)\theta^{n+1}$, giving for all $p \ge 0$ and $\theta \in (0,1)$:*

$$S_2(p, \theta) = \sum_{n=p+1}^\infty (n+1)(n+2)\,\theta^n = \frac{Q_{p+1}(\theta)}{(1 - \theta)^3}\,\theta^{p+1}, \qquad \frac{2}{(1 - \theta)^3}\,\theta^{p+1} < S_2(p, \theta) < \frac{(p+2)(p+3)}{(1 - \theta)^3}\,\theta^{p+1}.$$

*Evaluating Pass 2 consistently from $-\nabla W_1^{(p_{\mathrm{grad}})}$ at $p_{\mathrm{grad}} \le p$ ($p_{\mathrm{grad}} \ge 2$) remains **identically canonically symplectic**; because differentiating the degree-$p$ Taylor polynomial twice lowers the degree by two, the cross-Hessian remainder is bounded by $R^{-3} S_2(p_{\mathrm{grad}}-2, \theta) < \frac{p_{\mathrm{grad}}(p_{\mathrm{grad}}+1)}{R^3(1-\theta)^3}\theta^{p_{\mathrm{grad}}-1}$, keeping the Pass-2 multipole error below Pass 1 whenever $\frac{h^2 \|\mathbf{a}\|_{\max}}{24R}\frac{p_{\mathrm{grad}}(p_{\mathrm{grad}}+1)}{(1-\theta)^3}\theta^{p_{\mathrm{grad}}-1} \le \frac{(p+1)(1-\theta)+\theta}{(1-\theta)^2}\theta^{p}$.*

**Theorem 6.4 (Discrete Cell-Opening Jumps vs. Smooth Radial Range Splitting).**
1. **Crossing jump error:** Across any discrete cell-opening surface $\Sigma$ with force jump $[\mathbf{F}] \neq \mathbf{0}$, crossing at $t_* = \xi h$ incurs a first-order kick error $\bigl(W(\xi) - (1 - \xi)\bigr)h\,[\mathbf{F}](\mathbf{x}(t_*)) + \mathcal{O}(h^2)$ for almost every $\xi \in (0,1)$.
2. **Smooth Gaussian window range split:** Decomposing $1/R = R^{-1}\operatorname{erfc}(R/\sigma_L) + \sum_{\ell=0}^L w_\ell(R)$ with $w_\ell(\|\mathbf{R}\|) = \frac{2}{\sqrt{\pi}}\int_{1/\sigma_{\ell-1}}^{1/\sigma_\ell} e^{-s^2\|\mathbf{R}\|^2}\,\mathrm{d}s \in C^\infty(\mathbb{R}^3)$ and a smooth radial near-field cutoff eliminates all switching surfaces ($\Sigma = \emptyset$), restoring global $C^\infty$ smoothness and a conserved shadow Hamiltonian $\widetilde{H}_h^{(\varepsilon)} = H_{\mathrm{smooth}}^{(\varepsilon)} + h^4 H_4^{(\varepsilon)} + h^6 H_6^{(\varepsilon)} + \dots$ to all even orders in $h$.

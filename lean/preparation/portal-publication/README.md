# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Must an optimal asymmetric Bell witness distinguish detection failure at every input?

## Original statement

    Let $X=\{0,1,2\}$ and $Y=\{0,1,2,3\}$ be Alice’s and Bob’s input sets, and let $O=\{0,1,F\}$ be the output alphabet after adding the failure outcome $F$. Use the lossy version $p_\eta$ of the generalized PR box defined below. Suppose a real coefficient array $s=(s^{xy}_{a'b'})$ with $x\in X$, $y\in Y$, $a',b'\in O$, and a real bound $k$ give a Bell inequality valid on the local polytope. Thus
    $$
    \sum_{x\in X,\,y\in Y}s_{f(x)g(y)}^{xy}\le k
    \qquad\text{for all }f:X\to O,\ g:Y\to O.
    $$
    
    Suppose the same pair $(s,k)$ is strictly violated by $p_\eta$ at every efficiency above the no-signalling threshold:
    $$
    \sum_{x\in X,\,y\in Y}\sum_{a',b'\in O}s_{a'b'}^{xy}\,p_\eta(a',b'\mid x,y)>k
    \qquad \left(\tfrac59<\eta\le1\right).
    $$
    
    Must every such pair $(s,k)$ distinguish failure from each successful output at each input of both parties, in the following sense?
    $$
    \forall x\in X\ \forall a\in\{0,1\}\ \exists y\in Y\ \exists b'\in O:
    \quad s_{Fb'}^{xy}\ne s_{ab'}^{xy},
    $$
    $$
    \forall y\in Y\ \forall b\in\{0,1\}\ \exists x\in X\ \exists a'\in O:
    \quad s_{a'F}^{xy}\ne s_{a'b}^{xy}\,?
    $$
    
    A negative answer amounts to a single witness of the same threshold with an input of either party at which the failure coefficients agree with those of some successful output for every input and output of the other party.

## Source or original work

    Thomas Cope, The Binary-Outcome Detection Loophole, supplementary material on the optimal inequality for the asymmetric case, spanning printed pages ten and eleven.

## Definitions and assumptions

    For the generalized PR box of this scenario, write $x_2$ and $y_2$ for the two-bit expansions of the input labels, with leading zeroes as needed. For $a,b\in\{0,1\}$, the box is
    $$
    p(a,b\mid x,y)=
    \begin{cases}
    \tfrac12 & \text{if } a\oplus b=x_2\cdot y_2\bmod 2,\\
    0 & \text{otherwise.}
    \end{cases}
    $$
    
    Each successful marginal is uniform. For $\eta\in[0,1]$, independently retain each party’s output with probability $\eta$ and otherwise replace it by $F$. This gives
    $$
    p_\eta(a,b\mid x,y)=\eta^2p(a,b\mid x,y),\qquad
    p_\eta(F,b\mid x,y)=p_\eta(a,F\mid x,y)=\tfrac12\eta(1-\eta),\qquad
    p_\eta(F,F\mid x,y)=(1-\eta)^2,
    $$
    where $a,b\in\{0,1\}$. The local polytope on $O$ is the convex hull of all deterministic response pairs $f:X\to O$ and $g:Y\to O$.

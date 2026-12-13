# Ten additions to a 26-point block

Mitchel Fultz

Call a family *strongly sunflower-free* if $A\cap B=A\cap C=B\cap C$ implies $A=B=C$, allowing repetitions. Such a family is Sperner: take $A=B\subseteq C$.

## The block

Write a set as $(c,u,v)$, where $c$ is a six-bit mask and $u,v$ are ten-bit masks on disjoint sets of coordinates, the *pendants*. Bit $i$ has weight $2^i$. The two ports are bits 0 and 1 of $c$, in that order.

For completeness, the following gives [Du's block][Du] in terms of the four lists $X,H,E_1,E_2$ in [CoreMasks.lean](C49a/CoreMasks.lean). For $b\in\{0,1\}$ put

$$
P_b=\{\lfloor h/2\rfloor:h\in H,\ h\bmod 2=1-b\}.
$$

Here $H$ is the [121-set family on 11 points][H], with bit 0 as root. For $x=4c+2j+i$, where $i,j\in\{0,1\}$, take all triples $(c,u,v)$ with

$$
(u,v)\in
\begin{cases}
P_i\times P_j & (x\in X),\\
\{0\}\times P_j & (x\in E_1),\\
P_i\times\{0\} & (x\in E_2).
\end{cases}
$$

The three rules are applied separately. To these 105,476 sets adjoin

$$
\begin{aligned}
(c,1023,0) &\qquad c\in\{5,6,18,33,48\},\\
(c,0,1023) &\qquad c\in\{6,9,12,33,34\}.
\end{aligned}
$$

To check strong sunflower-freeness it remains to consider triples whose first member is new. On its full pendant, equality of the three intersections forces the other two traces to agree. On its empty pendant those traces must be disjoint, so at least one must be empty: any two nonempty traces intersect.

It therefore suffices to label a trace by its class $\{0\},P_0,P_1$ or $\{1023\}$. Retain the core mask. For each of the ten new members and each ordered pair of the $27+6+6+10=49$ resulting profiles, test equality of the core intersections, agreement of the two labels on the full side and the presence of an empty label on the other side. Only the constant triples pass. Since each new profile specifies a unique set, this proves the assertion. See `cross_cert` and `extra_strong` in [Block26.lean](C49a/Block26.lean).

The [Python check](../verify_uncompressed.py) instead works with the integers $c+2^6u+2^{16}v$. It traverses triples of binary prefixes, admitting just $000,001,010,100,111$ at each nonport coordinate. It counts the surviving ordered triples by the two remaining three-bit patterns. For one block both patterns must be admissible; for two blocks the outer patterns must be admissible and the inner patterns complementary. In each case the count equals the number of constant triples.

## Open chains

Use [opposite-port gluing][DEGKM]. Keep pairs of sets with complementary bits at the two ports to be joined, then delete both ports. Deleting one coordinate is injective on a Sperner family. To see that gluing preserves strong sunflower-freeness, consider three glued sets with equal pairwise intersections. Of the two complementary triples of deleted bits, at least one has weight other than two. Restoring that bit on its side preserves equality of the intersections. Thus the three sets on that side agree, so the deleted bit on the other side is constant as well. The three sets on the other side must then agree.

Let $N_{ij}$ count the sets with left and right bits $i,j$. Write $J$ for the matrix interchanging the two coordinates and $\mathbf 1=(1,1)^t$. The additions contribute $(2,4,4,0)$ in row order. Thus

$$
N=\begin{pmatrix}16010&26421\\26421&36634\end{pmatrix},
\qquad
M=NJ=\begin{pmatrix}26421&16010\\36634&26421\end{pmatrix}.
$$

An open chain of $k$ copies has $24k+2$ points and $L_k=\mathbf 1^t M^k\mathbf 1$ sets, since $J\mathbf 1=\mathbf 1$. The Perron root is $\rho=26421+\sqrt{16010\cdot36634}$. Hence $L_k^{1/(24k+2)}\to\rho^{1/24}$, and for $q=1.570435863839853$,

$$
C_{49}\ge \rho^{1/24}>q,
\qquad (q^{24}-26421)^2<586510340.
$$

The last inequality is rational. The [Lean proof](Solution.lean) also uses monotonicity of $f$ between consecutive chain dimensions to obtain $f(n)>q^n$ for all sufficiently large $n$.

## A finite certificate

Take $S=10^{80}$ and form the integer matrices

$$
A_0=\lfloor SM/q^{24}\rfloor,\qquad
A_{r+1}=\lfloor A_r^2/S\rfloor,
$$

with floors taken entrywise. Nonnegativity gives $A_r/S\le (M/q^{24})^{2^r}$ entrywise. The [verifier](../verify_uncompressed.py) checks by integer arithmetic that

$$
100\,\mathbf 1^t A_{45}\mathbf 1>109\,S q^2.
$$

Thus for $k=2^{45}$ and $n=24k+2=844{,}424{,}930{,}131{,}970$ we have $L_k>(109/100)q^n$. Taking disjoint products of this one family preserves strong sunflower-freeness coordinate by coordinate, so the finite check alone gives $C_{49}\ge L_k^{1/n}>q$.

## Choice of ports

For this block, the ports used above maximize the size of every open chain, even if the ordered pair may vary from copy to copy.

Let $B$ be the count matrix for any ordered pair of distinct coordinates. The [verifier](../verify_uncompressed.py) checks for all $26\cdot25=650$ choices that, writing $B=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$,

$$
a\le c,\qquad a+b\le c+d,\qquad
a\le16010,\qquad a+b\le42431,\qquad a+c\le42431.
$$

Let $D=\{(x,y)^t:x\ge y\ge0\}$. Its generators are $(1,0)^t$ and $\mathbf 1$. The first two inequalities give $JB D\subseteq D$. The same holds with $B^t$ in place of $B$, since reversing the ports transposes the matrix. On the four pairs of generators the last three inequalities and equality of the total counts give

$$
u^t Bv\le u^t Nv\qquad(u,v\in D)
$$

by bilinearity. In $\mathbf 1^t B_1 J B_2 J\cdots J B_k\mathbf 1$, the vectors immediately to the left and right of any one factor $B_i$ belong, after transposing the left vector, to $D$. Replacing that factor by $N$ cannot decrease the count. Repeat for each factor.

[Du]: https://github.com/math-optimization-problems/c49a-sunflower-capacity/tree/9ce18c618dca636f3bbdf02f5304ba8b5ff20489
[H]: https://github.com/joshua17-create/sunflower-lower-bound/tree/6e34d78ab482f4cfd5a5ece62a6d06141e3e8c8d
[DEGKM]: https://doi.org/10.1006/jcta.1997.2778

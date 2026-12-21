# A proof of the upper half of Spiro’s Signed-Tree Conjecture

James Chang · Working proof, revised December 20, 2026 (Pacific).

The bound, attainment, and classification of maximizers have received internal review and are covered by the [Lean formalization](../Solution.lean). The manuscript has not received external review.

For a finite tree \(T\) and an edge signing \(\sigma:E(T)\to\{-1,1\}\), let
\[
W_\sigma(T)=\sum_{\{u,v\}\subseteq V(T)}
       \left|\sum_{e\in E(P_{uv})}\sigma(e)\right|,
\qquad W_*(T)=\min_\sigma W_\sigma(T),
\]
where the outer sum is over distinct unordered vertex pairs.

Write \(D_{p,q}\) for the double star formed by attaching \(p\) and \(q\) leaves to the two endpoints of an edge. It is **balanced** if \(|p-q|\le1\). We allow zero leaves on one side, so \(D_{0,n-2}\) is the star.

**Theorem.** For every \(n\ge5\),
\[
\max_{|V(T)|=n} W_*(T)=
 \left\lfloor\frac{7n^2-20n+24}{12}\right\rfloor.
\]
The balanced double star attains the maximum. **For \(n\ge8\) it is the unique maximizer up to isomorphism.** The only additional maximizers are the star for \(n=5,6,7\) and \(D_{1,4}\) for \(n=7\).

This proves the upper half of [Spiro’s conjecture](https://arxiv.org/abs/2106.11869). The lower half is false by [Guo, Wang, and Wang](https://arxiv.org/abs/2208.01984). The proof below does not use tree enumeration.

The main step is a signing lemma. When a branch cannot realize a prescribed sign count exactly, it can compensate for the squared discrepancy by saving on pairs inside that branch. To exclude equality after rounding, we will show that every tree outside the stated list saves at least one full unit below the unrounded bound.

## 1. Targeted signings of a rooted tree

Start with a properly two-colored rooted tree and call the colors **even** and **odd**. In this lemma the root can have either color. Assign height \(0\) to the even vertices and height \(+1\) or \(-1\) to the odd vertices. Sign an edge from parent to child by the height of the child minus the height of the parent. This is always \(+1\) or \(-1\). For vertices \(i,j\) the signed path sum is \(h(i)+h(j)-2h(w)\), where \(w\) is their lowest common ancestor.

Let \(a\) be the number of odd vertices, \(x\) the number of positively signed heights among them, and \(G\) the following sum over unordered pairs of distinct odd vertices with odd lowest common ancestor: add \(+1\) if both heights match the ancestor’s, and \(-1\) otherwise. For an even vertex \(y\), let \(M_y\) count the odd vertices whose lowest common ancestor with \(y\) is odd and whose height is opposite to that ancestor’s.

**Lemma 1.** For any real \(r\in[0,a]\), there is a choice of heights such that
\[
G\ge (x-r)^2-\operatorname{dist}(r,\mathbb Z)^2,\qquad
M_y\le\min(x,a-x)\quad\text{for every even }y.
\]
In addition, one may require \(x\le a/2\) if \(r\le a/2\).

*Proof.* Induct on the subtree size. If \(a=0\) or \(1\), choose a nearest integer to \(r\) for \(x\), breaking an \(a=1\) tie toward \(0\). There are no distinct odd pairs, and \(M_y=0\), since any odd ancestor of an odd vertex is that vertex itself.

Simultaneously reversing the nonzero heights preserves \(G\) and all \(M_y\). It exchanges \(x\) with \(a-x\), so it cannot increase the squared error if \(r\le a/2\) but \(x>a/2\). Thus we can assume \(r\le a/2\). A result for \(r>a/2\) follows by complementing the result for \(a-r\).

If the root is even, distribute the target \(r\) among the children in order, filling whole child subtrees so that at most one child receives a target strictly between zero and its odd population. In each subtree with target zero or its full odd population, give all odd vertices the corresponding uniform sign. There is no cross-child contribution to \(G\) or to any \(M_y\). If no child receives a partial target, then \(x=r\), \(G\ge0\), and every \(M_y=0\), as required. Otherwise the partial target has the same fractional part as \(r\), and the error in that child is the global error. Apply induction to that child and, if necessary, reverse the whole subtree to meet \(x\le a/2\).

If the root is odd, make its height negative. Partition the \(a\) odd vertices by child subtree and the singleton root, and let \(m_0\) be the largest part size. If \(m_0\le a-r\), make all odd heights negative. The cross-part pairs, all with odd ancestor at the root, number at least \(a(a-m_0)/2\ge ar/2\ge r^2\), and every \(M_y=0\).

Otherwise the largest part is a child subtree of size \(m_0>a-r\ge a/2\). Put \(t=a-m_0<r\) and make all odd vertices outside that child negative. In the child use induction at target \(r-t\in[0,m_0/2]\), obtaining \(x\le m_0/2\). Cross pairs between the child and the \(t\) other odd vertices give credit \(t(m_0-2x)\); other pairs outside the child give nonnegative credit. Since
\[
(x-r+t)^2+t(m_0-2x)=(x-r)^2+t(a-2r)\ge (x-r)^2,
\]
and \(t\) is an integer, the result follows for \(G\). An even vertex inside the child receives no mixed-pair excess from outside it; one outside the child can receive excess from at most the \(x\) positive vertices inside it. Both bounds are at most \(\min(x,a-x)\). \(\square\)

## 2. A bound from one edge

Fix an edge \(uv\), give it sign \(+1\), and root its two components at \(u,v\), respectively. On the \(u\)-side there are \(a\) odd vertices and \(C\) even vertices other than \(u\). On the \(v\)-side write \(b,D\) for the corresponding counts. Within a side, even and odd mean parity of distance from that side’s root. If \(u\) has global color \(A\) and \(v\) has global color \(B\), the global color sizes (also denoted \(A,B\)) are
\[
A=b+C+1,\qquad B=a+D+1.
\]
For each branch of the \(u\)-side at \(u\) let \(C_i\) count its even vertices, and similarly define \(D_i\) on the \(v\)-side at \(v\). Put
\[
J=\sum_{i<j}C_iC_j+\sum_{i<j}D_iD_j,\quad
k=(n-1)/3,\quad Q(s,t)=s^2+st+t^2.
\]

Apply Lemma 1 on each side. Let \(x,y\) be the resulting positive odd-height counts and let \(X=a-x,\ Y=b-y\) be the negative counts. Denote the two values of \(G\) by \(G_u,G_v\).

Compare the signing to the following signed double star with the same centers. Keep the odd vertices as leaves at their respective centers, with their chosen height signs. Move the \(C\) even vertices to \(v\) as positive leaves, and the \(D\) even vertices to \(u\) as positive leaves. Its leaf populations are \(B-1,A-1\). Counting center pairs, center–leaf pairs, and leaf pairs using the bridge sign \(+1\) gives its index
\[
F(X,Y)=\frac{n^2-5n+4}{3}+AB+2Q(X-k,Y-k).
\tag{1}
\]

The comparison with the actual signing is as follows.

- Odd pairs on the same side differ from the double-star cost by \(-2G_u\) and \(-2G_v\) in total. For odd lowest common ancestor the difference is \(-2\) if both heights match the ancestor’s, and \(+2\) otherwise. For even lowest common ancestor the costs agree.
- Even noncenter vertices of one side save \(2\) each against their own center. Opposite-side even noncenter pairs save \(2\) each. Even noncenter pairs in distinct branches on a side save \(2\) each; in the same branch their actual cost is at most the comparison cost \(2\).
- An even noncenter \(z\) and odd vertex on the same side have actual cost \(1\), with an extra \(2\) only for the \(M_z\) events. On the \(u\)-side their comparison cost is \(1\), with \(2\) extra for the \(x\) positive odd vertices. Thus Lemma 1 gives no net increase. The \(v\)-side is the same.
- All other costs agree, including odd pairs on opposite sides and mixed noncenter pairs on opposite sides.

Consequently the signed index of this \(T\) is at most
\[
F(X,Y)-2(G_u+G_v+C+D+CD+J).
\tag{2}
\]
Lemma 1 removes the two credits in exchange for optimizing over the entire integer box. To see this, fix any integer \(Y_0\in[0,b]\), and view \(Q(X-k,Y_0-k)\) as a monic quadratic in \(X\). Complete the square. If its real center is in \([0,a]\), apply Lemma 1 with the corresponding target for the *positive* count to achieve a quadratic value minus \(G_u\) no larger than the minimum over integer \(X\in[0,a]\). If its center lies outside the interval, use the homogeneous choice at the closer endpoint, which has \(G_u\ge0\). Now hold the achieved \(X\) fixed and apply the same argument in \(Y\). Choosing \(Y_0\) from a minimizer of the integer box yields
\[
W_*(T)\le \frac{n^2-5n+4}{3}+AB+
 2\left[\min_{\substack{X,Y\in\mathbb Z\\0\le X\le a,\ 0\le Y\le b}}
    Q(X-k,Y-k)-C-D-CD-J\right].
\tag{3}
\]

Write \(H_n=(7n^2-20n+24)/12\). Since \(AB=(n^2-(A-B)^2)/4\), it suffices to find an edge for which
\[
\min Q\le \frac13+\frac{(A-B)^2}{8}+C+D+CD+J.
\tag{4}
\]

**Edges with \(a,b\ge K:=\lfloor n/3\rfloor\).** Take \(X=Y=K\). Since \(|K-k|\le1/3\), we have \(Q(K-k,K-k)\le1/3\), so (3) gives
\[
W_*(T)\le H_n-\frac{(A-B)^2}{4}-2(C+D+CD+J).
\]
Equality with \(\lfloor H_n\rfloor\) therefore requires \(C=D=0\) and \(|A-B|\le1\). With no vertices at distance two from either root on its own side, every noncenter vertex is a leaf adjacent to its root. The leaf populations are \(B-1,A-1\), so this is a balanced double star.

## 3. Choosing an edge or finding a good root

Suppose \(n\ge6\) and \(T\) is not a star. Both global color sizes are at least \(2\). Put \(m=K-1\). At a vertex of global color \(A\), let \(A_i,B_i\) be the populations in its branches. Use the following rule at each vertex, with its own color named \(A\) in the rule:

1. If some \(A_i\ge K\), direct an arrow from the vertex into any such branch.
2. Otherwise, if some \(B_i>2B/3\), direct an arrow into that branch.
3. Otherwise, leave the vertex without an arrow.

**Vertex without an arrow.** Root the tree there and alternate signs down each branch, choosing its initial sign independently. Write \(\delta=\min|\sum_i \pm B_i|\). Each opposite-color pair contributes \(1\). Pairs of \(A\)-vertices cost at most \(2\) within a branch and zero otherwise. Pairs of \(B\)-vertices cost at most \(2\) when their branch signs agree (including within a single branch), and zero otherwise. Choose signs attaining \(\delta\). The two groups of \(B\)-vertices then have sizes \(B_\pm=(B\pm\delta)/2\), giving
\[
W_*(T)\le AB+2\sum_i\binom{A_i}{2}+2\binom{B_+}{2}+2\binom{B_-}{2}
=AB+\frac{B^2+\delta^2}{2}+\sum_i A_i^2-n+1=:U.
\]
We have \(\delta\le B/3\). If some \(B_i\in[B/3,2B/3]\), take it as one part. Otherwise accumulate terms of size at most \(B/3\) until reaching that interval. Also \(\sum A_i^2\le (A-1)\min(m,A-1)\). These estimates give \(U\le H_n\). Indeed, for \(A\ge n/3\) use \(m\le n/3-1\) to get \(H_n-U\ge (4A-n)^2/36+A-n/3\). For \(2\le A\le n/3\), use \((A-1)^2\) for the sum of squares to get
\[
H_n-U\ge n^2/36-2n/3+nA/9-5A^2/9+2A.
\]
The right side is concave in \(A\), with endpoint values \((n-8)^2/36\) and \(n^2/324\).

If any \(B_i\ge2\), pair the root’s neighbor in that branch with another \(B\)-vertex there. The estimate \(U\) counts \(2\) for this pair, but the path goes straight down the branch for an even number of alternating edges, so its cost is zero. Thus \(W_*(T)\le H_n-2\).

Otherwise every \(B_i=1\), so \(\delta\le1\). Using \(\sum A_i^2\le(A-1)(n/3-1)\) and completing the square gives
\[
H_n-U\ge \frac{(n-2(A+1))^2}{12}+\frac{(A+1)^2}{6}-1.
\]
This is at least \(1\) if \(A\ge3\), or if \(A=2\) and \(n\ge9\). In the remaining cases \(A=2\), so the sole other \(A\)-vertex is at distance two from the root and all \(B\)-vertices are neighbors of the root. Thus \(T=D_{1,n-3}\). Here \(\sum A_i^2=1\) and \(\delta=B\bmod 2\), giving \(U=B+\lceil B^2/2\rceil\). For \(n=6,7,8\) these values are \(12,18,24\), respectively, while the floors are \(13,18,26\). Only \(D_{1,4}\) at \(n=7\) can tie.

**Every vertex has an arrow.** Following arrows in a finite tree leads to an edge with mutual arrows. The two arrows cannot be of different types. For example, if the \(A\)-vertex’s arrow is type 1, the other side contains at least \(K\) vertices of color \(A\). If the \(B\)-vertex’s arrow toward it is type 2, the \(A\)-vertex’s side contains more than \(2A/3\), so the \(B\)-vertex’s side contains less than \(A/3\le (n-2)/3\le K\), a contradiction. If both arrows are type 1, then \(a,b\ge K\), so Section 2 allows equality only for a balanced double star.

Finally, if both arrows are type 2, then \(a<B/3,\ b<A/3\), so \(a,b\le m\). Further, \(C_i,D_i\le m\) because neither vertex had a type 1 choice. Write \(J_C=\sum_{i<j}C_iC_j\) and similarly \(J_D\). Then \(J_C\ge m(C-m)\): this is trivial if \(C\le m\), follows from \(\sum C_i^2\le m C\) if \(C\ge2m\), and for \(m<C<2m\) follows by concentrating the masses into \(m,C-m\) to maximize their sum of squares. Also \(J_C\ge0\). These imply
\[
bC+J_C\ge m(A-1-m)_+,
\qquad aD+J_D\ge m(B-1-m)_+,
\]
where \(z_+=\max(z,0)\). For the first inequality, if \(C\ge m\) subtract \(m(b+C-m)\) and use \(b(C-m)\ge0\). If \(C<m\) and \(b+C>m\), use \(bC-m(b+C-m)=(m-b)(m-C)\ge0\). If \(b+C\le m\), the right-hand side is zero. The second inequality is symmetric.

Take \(X=a,Y=b\) in (4). Direct expansion gives
\[
Q(a-k,b-k)-C-D-CD-J
 =\frac{(n-1)^2}{3}-AB+1-bC-aD-J.
\]
By the preceding inequalities, the right side of (4) minus its left side is at least
\[
L:=-\frac{5n^2}{24}+\frac{AB}{2}+\frac{2n}{3}-1
 +(K-1)\big[(A-K)_++(B-K)_+\big].
\tag{5}
\]
For fixed \(n\) this is symmetric and piecewise concave as a function of \(A\in[2,n-2]\), since \(B=n-A\). On \([2,n/2]\) the only possible interior breakpoint is \(K\). It suffices to test \(A=2,K,n/2\), and the last value is at least the value at \(K\) because the positive-part sum is constant on \([K,n/2]\) while \(AB\) increases. For \(n=3K+r\), the table gives \(24L\).

| \(r\) | \(A=2\) | \(A=K\) |
|---:|---:|---:|
| 0 | \(3K^2+24K-24\) | \(3K^2+24K-24\) |
| 1 | \(3K^2+18K-13\) | \(3K^2+30K-37\) |
| 2 | \(3K^2+12K-12\) | \(3K^2+36K-60\) |

Each entry is at least \(24\) for \(K\ge2\). Hence \(L\ge1\), and the factor of \(2\) in (3) gives \(W_*(T)\le H_n-2\).

**Five vertices.** Any nonstar on five vertices has an edge with neither endpoint a leaf. For this edge \(a,b\ge1=K\), so Section 2 again gives the bound and forces balance in the equality case.

## 4. Attainment and the small orders

**Balanced double stars.** On any double star, (1) is exact for every signing after a possible global sign reversal to make the bridge positive. For the balanced double star, \(AB=\lfloor n^2/4\rfloor\) and both leaf populations are at least \(K\) for \(n\ge5\). The choice \(X=Y=K\) minimizes \(Q\). Indeed, for integers \(s=X-K,\ t=Y-K\),
\[
Q(X-k,Y-k)-Q(K-k,K-k)=Q(s,t)+(3K-n+1)(s+t)
\]
is an integer. It cannot be negative since \(Q\ge0\) and \(Q(K-k,K-k)\le1/3\). Thus
\[
0\le H_n-W_*(T)
=\frac{n^2}{4}-\left\lfloor\frac{n^2}{4}\right\rfloor
 +\frac23-2Q(K-k,K-k)\le\frac14+\frac23<1.
\]
Integrality gives \(W_*(T)=\lfloor H_n\rfloor\).

**The extra double star at seven vertices.** For \(D_{1,4}\), take \(X\) on the one-leaf side. Here \(k=2\) and \(X\le1\), so the positive definite form \(Q(X-2,Y-2)\) takes positive integer values. It equals \(1\) at \((X,Y)=(1,2)\). Formula (1) gives \(W_*=6+2\cdot5+2=18=\lfloor H_7\rfloor\).

**Stars.** Only pairs of leaves with equal signs contribute beyond the \(n-1\) edges. Splitting the leaf signs as evenly as possible therefore minimizes the index, giving \(W_*=\lceil(n-1)^2/2\rceil\). For \(n=5,6,7\) this gives \(8,13,18\), respectively, all equal to \(\lfloor H_n\rfloor\). For \(n\ge8\),
\[
H_n-W_*\ge H_n-\frac{(n-1)^2+1}{2}
=\frac{(n-2)(n-6)}{12}\ge1.
\]
This completes the classification. \(\square\)

**Orders below five.** For \(n=1,2,3\) there is only one tree up to isomorphism, with index \(0,1,2\), respectively. These values agree with \(\lfloor H_n\rfloor\). At \(n=4\) the star has index \(5\). The path has index \(4\), since the three edges and the path of length three each cost at least \(1\), and alternating signs attain this lower bound. The star is therefore the unique maximizer at four vertices. Since \(\lfloor H_4\rfloor=4\), \(n=4\) is the only positive integer for which the floor formula fails to give the maximum.

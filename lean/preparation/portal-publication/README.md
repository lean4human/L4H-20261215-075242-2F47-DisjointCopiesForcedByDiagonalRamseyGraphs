# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Vertex-disjoint copies forced by diagonal Ramsey graphs

## Original statement

    Let $G$ be a finite simple graph with at least one vertex, let $n\ge 1$ be an integer, and let $F$ be a finite simple graph. If $F\to(nG,nG)$, must $F$ contain at least $\left\lfloor r(nG,nG)/|V(G)|\right\rfloor$ pairwise vertex-disjoint copies of $G$?

## Source or original work

    S. A. Burr, P. Erdős, R. J. Faudree, C. C. Rousseau and R. H. Schelp, Ramsey-minimal graphs for multiple copies, Indagationes Mathematicae 40 (1978), 187–195, also published as Proceedings 81(2), DOI 10.1016/1385-7258(78)90036-7. Printed p. 194, final question in “Questions”.

## Definitions and assumptions

    Here $nG$ denotes the vertex-disjoint union of $n$ copies of $G$. The notation $F\to(A,B)$ means that every red–blue edge coloring of $F$ contains a red copy of $A$ or a blue copy of $B$. The ordinary Ramsey number $r(A,B)$ is the least integer $N$ with $K_N\to(A,B)$, where $K_N$ is the complete graph on $N$ vertices. Copies are ordinary subgraphs. The copies counted in the conclusion are taken in $F$ itself.

## Source attribution

Authors: S. A. Burr, P. Erdős, R. J. Faudree, C. C. Rousseau, R. H. Schelp

Location: Printed p. 194, Questions, final sentence. The floor notation is defined on p. 188 and copies are identified as disjoint at the start of Multiple Copies on p. 192.

Burr, Erdős, Faudree, Rousseau and Schelp asked the diagonal question. Their Corollaries 8 and 9 establish the asserted packing bound for edges and triangles, respectively.

Previous manuscript commit: `667f3a798e45fd2995d213a077626b0e5119ed07`

## 中文题名

对角 Ramsey 图中必有的顶点不交副本

## 中文题面

设 $G$ 是至少有一个顶点的有限简单图，$n\ge 1$ 为整数，$F$ 是有限简单图。若 $F\to(nG,nG)$，则 $F$ 是否必然包含至少 $\left\lfloor r(nG,nG)/|V(G)|\right\rfloor$ 个两两顶点不交的 $G$ 副本？

## 中文假设

$nG$ 表示 $n$ 个 $G$ 的顶点不交并。$F\to(A,B)$ 表示任意将 $F$ 的边染成红、蓝两色，必有红色的 $A$ 副本或蓝色的 $B$ 副本。普通 Ramsey 数 $r(A,B)$ 是最小的整数 $N$，使 $K_N\to(A,B)$ 成立，其中 $K_N$ 是 $N$ 个顶点的完全图。副本按普通子图计算。结论在整个 $F$ 中计数。

## 中文来源说明

S. A. Burr、P. Erdős、R. J. Faudree、C. C. Rousseau、R. H. Schelp，《Ramsey-minimal graphs for multiple copies》，Indagationes Mathematicae 40（1978），187–195 页，Proceedings 81(2)，DOI 10.1016/1385-7258(78)90036-7。 印本第 194 页 Questions 节最后一问。

## Mathematical value

The target tests whether every diagonal Ramsey host contains the number of disjoint copies that the least complete Ramsey host contains.

## 中文价值说明

冻结目标检验普通 Ramsey 数给出的副本数下界是否适用于每一个对角 Ramsey 宿主。

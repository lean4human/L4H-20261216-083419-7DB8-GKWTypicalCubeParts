# Typical composition of binary cube partitions

## Original statement

For a uniform partition with allowed dimensions $\{1,2\}$, $\{0,1,2\}$ or all dimensions, divide the numbers of squares, edges, singletons and vertices in parts of dimension at least three by $n$. The resulting vector converges in probability to $(\alpha,p,0,0)$.

## Source or original work

Guo, Kuang and Wang give the proof in the cited edition.

## Definitions and assumptions

A subcube of the binary cube fixes some coordinates. Its dimension counts the free coordinates. Put $n=2^{d-1}$. Write $f_D(d)$ for the number of partitions with dimensions in $D$, a single index for one allowed dimension and no index for unrestricted dimensions. $p=\sqrt3-1$, $\alpha=(1-p)/2$, $\gamma=-\log p-\alpha$, $a=n(\log d-1+\gamma)$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On some problems of subcube partitions

https://arxiv.org/pdf/2612.06977v1

File SHA-256: 7910b2d62731cc1805027b4c153c29045c5f75af0f08e5a6210fd5f400b5b1cb

p. 4, Theorem 1.4

Theorem 1.4 . Let P_{d} be chosen uniformly at random from any one of \mathcal{P}_{\{1,2\}}(d) , \mathcal{P}_{\{0,1,2\}}(d) , and \mathcal{P}(d) . Let S_{d} , E_{d} , U_{d} , and W_{d} denote the number of square parts, the number of edge parts, the number of singleton vertices, and the number of vertices in parts of dimension at least three in P_{d} , respectively. Then S_{d}/n\to\alpha , E_{d}/n\to p , U_{d}/n\to 0 , and W_{d}/n\to 0 in probability as d\to\infty .

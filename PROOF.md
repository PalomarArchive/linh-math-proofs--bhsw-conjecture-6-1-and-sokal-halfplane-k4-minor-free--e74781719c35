# Chromatic Roots of Bounded-Degree Series–Parallel Graphs: The Brown–Hickman–Sokal–Wagner Conjecture with the Sharp Asymptotic Constant

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/bhsw-conjecture-6-1-and-sokal-halfplane-k4-minor-free>
- **Source problem:** arXiv:math/0012033
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25552281>
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

Brown, Hickman, Sokal and Wagner conjectured in 2001 that for some universal constant $C$ the chromatic roots of every series--parallel graph of maximum degree $k$ lie in $|z-1|\le Ck/\log k$. We prove this with $C=2$ and with the optimal asymptotic leading constant $1$: for $\Delta\ge3$, the chromatic roots $q$ of $K_4$-minor-free graphs of maximum degree at most $\Delta$ satisfy $|q-1|\le1/\rho^\star_\Delta$ for an explicit algebraic threshold $\rho^\star_\Delta$ with $1/\rho^\star_\Delta=(1+o(1))\Delta/\ln\Delta$; $K_{2,k}$ shows that $1$ cannot be lowered and that $C=1$ fails. In particular $\chi_G(q)\ne0$ whenever $\operatorname{Re}q>\Delta$, the $K_4$-minor-free case of Sokal's Conjecture 9.5$''$. The radius is exact for the Potts edge-weight class of Theorem A (real antiferromagnetic or (W) weights). The proof grades the radii of the Royle--Sokal transmissivity induction by both terminal degrees via geometric means and Cauchy--Schwarz log-convexity. We also reduce the subcubic case of Conjecture 9.5$''$ to 3-connected cubic bricks, verify it for $K_4$, and settle the half-plane statement for series--parallel compositions of prisms and M\"obius ladders.

\setcounter{tocdepth}{1}

\setcounter{section}{-1}

## Introduction and results

Sokal \cite[Conjecture 9.5$''$]{Sokal} conjectured that every chromatic root of every loopless graph of maximum degree $\Delta$ lies in the half-plane $\operatorname{Re}q\le\Delta$, which is attained by $K_{\Delta+1}$. For series--parallel graphs, Brown, Hickman, Sokal and Wagner \cite[Conjecture 6.1]{BHSW} proposed a sublinear disc: *there is a universal constant $C<\infty$ such that the chromatic roots of any series--parallel graph of maximum degree $k$ lie in the disc $|z-1|\le Ck/\log k$.* They also showed that $K_{2,k}$ has chromatic roots with $|z-1|=(1+o(1))k/\ln k$ \cite[Corollary 5.2]{BHSW}, so $C\ge1$ is necessary.

The strongest bound previously known for these graphs is linear. Royle and Sokal \cite[Theorems 1.4 and 5.1]{RS} proved that the chromatic roots of series--parallel graphs of maxmaxflow $\Lambda$ lie in $|q-1|<(\Lambda-1)/\log2$; since $\Lambda(G)\le\Delta(G)$, this gives a bound linear in $\Delta$, and no sublinear bound holds in terms of $\Lambda$ \cite[Theorem 3.11]{RS}. On the other side, Bencs, Huijben and Regts \cite{BHR} showed that the variant 9.5$'$ of Sokal's conjecture, which bounds the degrees of all vertices but one, fails for series--parallel graphs once $\Delta$ is large. We prove Conjecture 6.1 of \cite{BHSW} (Theorem A(2) below): the uniform bound holds with $C=2$ for every $k\ge2$, and $1$ is the optimal asymptotic leading constant, since the chromatic roots satisfy $|z-1|\le1/\rho^\star_k\le(1+o(1))k/\ln k$. The uniform bound with $C=1$ is false: by the expansion of the roots of $K_{2,k}$ quoted in the proof of Consequence 2, $K_{2,k}$ has chromatic roots with $|z-1|>k/\ln k$ for all large $k$. We also obtain the $K_4$-minor-free case of Conjecture 9.5$''$. For subcubic graphs that are not series--parallel we reduce Conjecture 9.5$''$ to the brick condition (0.2) on 3-connected cubic bricks (Theorem C), verify (0.2) for $K_4$ (Theorem D, giving Corollary D1), and prove the chromatic brick bound $|t_{B-e}|<\frac32$ for prisms and M\"obius ladders (Theorem E), which gives Corollary E1 for series--parallel compositions of these bricks.

### Conventions

Graphs are finite and loopless; multiple edges are allowed and count towards degrees. $\Delta(G)$ is the maximum degree. A *weighted graph* is a graph $G=(V,E)$ with complex edge weights $\mathbf v=(v_e)_{e\in E}$; its *Potts partition function* (multivariate Tutte polynomial, in the Fortuin--Kasteleyn form) is \[Z_G(q,\mathbf v):=\sum_{A\subseteq E}q^{k(A)}\prod_{e\in A}v_e ,\] where $k(A)$ is the number of connected components of $(V,A)$. For a positive integer $q$, \[Z_G(q,\mathbf v)=\sum_{\sigma:V\to\{1,\dots,q\}}\ \prod_{e=xy\in E}\big(1+v_e[\sigma(x)=\sigma(y)]\big) \tag{0.0}\] (expand the product: the term belonging to $A\subseteq E$ is $\prod_{e\in A}v_e$ times the number $q^{k(A)}$ of maps $\sigma$ that are constant on the components of $(V,A)$). The chromatic polynomial is $\chi_G(q)=Z_G(q,-\mathbf 1)$. An edge with $v_e=-1$ is called *chromatic*; a graph without specified weights has all $v_e=-1$, and we write $Z_G(q)$ when the weights are understood. $\overline{\mathbb D}(0,R)$ and $\mathbb D(0,R)$ are the closed and open discs of radius $R$. For $q\in\mathbb C\setminus\{0,1\}$ we always write \begin{gather*}
\alpha=\alpha_q:=-\frac1{q-1},\\
\text{so}\quad (q-1)\alpha=-1,\quad 1-\alpha=\frac q{q-1},\quad 1+\alpha=\frac{q-2}{q-1},\quad 1+2\alpha=\frac{q-3}{q-1}.
\end{gather*} No step of any proof below relies on a computer calculation; the decimal values quoted are illustrations only. The informal proofs were developed with AI language models, and part of Theorem A is checked in Lean; the final section states which claims are machine-checked.

### Statements

For an integer $\Delta\ge3$ let $\rho^\star_\Delta$ be the unique solution in $(0,1)$ of \[2\rho\left(\frac{1+\rho}{1+\rho^2}\right)^{\Delta-1}=1+\rho \tag{0.1}\] (Lemma 2.3). Let $W$ denote the principal branch of the Lambert function on $(0,\infty)$, $W(x)e^{W(x)}=x$.

\begin{namedthm}{Theorem A}[bounded-degree $K_4$-minor-free graphs]
Let $\Delta\ge3$ and let $G$ be a graph with no $K_4$ minor (equivalently, of treewidth $\le2$; every series--parallel graph is of this kind, whichever of the usual definitions of ``series--parallel'' is used) with $\Delta(G)\le\Delta$. Let $q\in\mathbb C$ with $|q-1|>1/\rho^\star_\Delta$, and let $\mathbf v$ be edge weights such that every edge $e$ satisfies \begin{gather*}
\text{(AF)}\quad -1\le v_e\le0\\
\text{or}\quad \text{(W)}\quad q+v_e\ne0\ \text{ and }\ \left|\frac{v_e}{q+v_e}\right|\le\frac1{|q-1|^2}.
\end{gather*} Then $Z_G(q,\mathbf v)\ne0$. In particular (all $v_e=-1$) \[\chi_G(q)\ne0\qquad\text{whenever}\qquad |q-1|>\frac1{\rho^\star_\Delta}.\] Moreover \[\frac1{\rho^\star_\Delta}<\min\!\left(\Delta-1,\ \frac{\Delta-1}{W\!\big(\frac{\Delta-1}2\big)}\right)=(1+o(1))\frac{\Delta}{\ln\Delta},\] and $1/\rho^\star_3=1.8392867\ldots$ is the Tribonacci constant (the real root of $x^3=x^2+x+1$). Consequently:

- **($K_4$-minor-free case of Sokal's Conjecture 9.5$''$.)** $\chi_G(q)\ne0$ whenever $|q-1|\ge\Delta-1$, in particular whenever $\operatorname{Re}q>\Delta$; the same holds for $Z_G(q,\mathbf v)$ with weights as above. (For $\Delta\le2$ the half-plane statement for $\chi_G$ is elementary: the blocks have at most one edge or are double edges or cycles, so the chromatic roots satisfy $|q-1|\le1$, lie in $\{0,1\}$ if $\Delta=1$, and equal $0$ if $\Delta=0$.)

- **(Brown--Hickman--Sokal--Wagner Conjecture 6.1, with the optimal asymptotic constant.)** Every chromatic root $z$ of a series--parallel graph of maximum degree $k\ge2$ satisfies $|z-1|<\frac{2(k-1)}{\ln k}<\frac{2k}{\ln k}$, so Conjecture 6.1 holds with the uniform constant $C=2$; and in fact $|z-1|\le 1/\rho^\star_k<\frac{k-1}{W((k-1)/2)}=(1+o(1))\,k/\ln k$ for $k\ge3$. The asymptotic leading constant $1$ cannot be lowered, because $K_{2,k}$ has chromatic roots with $|z-1|=(1+o(1))k/\ln k$ \cite[Corollary 5.2]{BHSW}; these roots even satisfy $|z-1|>k/\ln k$ for all large $k$, so the uniform bound with $C=1$ is false.

\end{namedthm}

(Numerically $1/\rho^\star_\Delta=1.8393,\ 2.5152,\ 3.1144,\ 3.6660,\ 5.6078,\ 9.6419,\ 19.4655,\ 33.2816$ for $\Delta=3,4,5,6,10,20,50,100$; these decimals are illustrations and are not used.) Condition (AF) is the real antiferromagnetic regime of the Potts model. Condition (W) says that $e$ transmits at most as much as two chromatic edges in series: by Corollary 1.2 below, $\frac{v_e}{q+v_e}=\alpha\,t_e$, where $t_e$ is the transmissivity of $e$, and a path of two chromatic edges has transmissivity $\alpha$; so (W) reads $|t_e|\le|\alpha|$. (This class of weights, ``(AF) or (W)'', is the one of \cite[Theorems 5.1 and 7.1 and the Remark after Theorem 5.1]{RS}.) More generally, for $0<\rho<1$ we write \begin{gather*}
(\mathrm W_\rho)\quad q+v_e\ne0\ \text{ and }\ \left|\frac{v_e}{q+v_e}\right|\le\frac{\rho}{|q-1|},\\
\text{i.e.}\quad |t_e|\le\rho ;
\end{gather*} thus (W) implies $(\mathrm W_\rho)$ whenever $|q-1|\ge1/\rho$. The proof gives a little more than stated: (W) may be weakened to $(\mathrm W_{\rho^\star_\Delta})$, and the degree of a series cut vertex is used only through its degrees on the two sides (each $\le\Delta-1$); see Theorem A$'$ in \S3.

\begin{namedthm}{Proposition S}[Theorem A is sharp as a weighted statement]
For every $\Delta\ge3$ and every $\rho'$ with $\rho^\star_\Delta<\rho'<1$ there are a series--parallel graph $H$ (multiple edges allowed; for $\Delta=3$, $H$ may be taken **simple**) with $\Delta(H)\le\Delta$ and real edge weights, each edge being chromatic or satisfying (W) at $q:=1-1/\rho'$, such that $Z_H(q,\mathbf v)=0$. Since $|q-1|=1/\rho'$ can be taken arbitrarily close to $1/\rho^\star_\Delta$, the radius $1/\rho^\star_\Delta$ in Theorem A cannot be replaced by any smaller number. (See Propositions 3.3 and 3.3$'$. The zero lies on the negative real axis and the non-chromatic weights are ferromagnetic, $v_e>0$; for chromatic polynomials see the paragraph on sharpness and the stronger statements of \cite{BHSW} below.)

\end{namedthm}

For the remaining theorems we need the terminology of \S1--\S2: a *2-terminal graph* $(F,s,t)$, its *type* $(a,b)=(\deg_Fs,\deg_Ft)$, its transmissivity $t_F(q)$, the graded radii $R_{a,b}(\rho)$ of Definition 2.4 and the target sets $\mathcal T_{a,b}\supseteq\{1\}\cup\overline{\mathbb D}(0,R_{a,b}(\rho))$ of Definition 2.7.

\begin{namedthm}{Theorem B}[series--parallel compositions of certified bricks]
Let $\Delta\ge3$, $0<\rho\le\rho^\star_\Delta$ and $q\in\mathbb C$ with $|q-1|>1/\rho$. Let $\mathcal B$ be a set of weighted 2-terminal graphs (``bricks'') $B$ of types $(a_B,b_B)\in\{1,\dots,\Delta-1\}^2$ such that \begin{gather*}
Z_B(q)\ne0\\
\text{and}\quad t_B(q)\in\mathcal T_{a_B,b_B}\\
\big(\text{for instance } t_B(q)\in\{1\}\cup\overline{\mathbb D}\big(0,R_{a_B,b_B}(\rho)\big)\big).
\end{gather*} Let $\mathcal W_\Delta(\mathcal B)$ be the class of weighted graphs $G$ with $\Delta(G)\le\Delta$ each of whose blocks with at least two edges is itself, for some choice of two terminals, obtained by series and parallel compositions from members of $\mathcal B$ and from single edges. If $G\in\mathcal W_\Delta(\mathcal B)$ and every edge of $G$ outside the bricks (that is, every single edge of these expressions and every bridge of $G$) satisfies (AF) or $(\mathrm W_\rho)$ --- for instance, is chromatic --- then $Z_G(q)\ne0$.

*Addendum (bricks of top type).* If all bricks have type $(\Delta-1,\Delta-1)$, the hypotheses on $\rho$, $q$ and $\mathcal B$ may be replaced by: $|q-1|>1/\rho^\star_\Delta$; every brick satisfies $Z_B(q)\ne0$ and $|t_B(q)|<|q-1|$; and every edge outside the bricks satisfies (AF) or (W).

\end{namedthm}

\begin{namedthm}{Corollary B1}[sharp disc exterior for $\mathcal W_\Delta(\{K_{\Delta+1}-e\})$]
For every $\Delta\ge3$ and every $G\in\mathcal W_\Delta(\{K_{\Delta+1}-e\})$ (terminals: the ends of $e$; all edges chromatic), $\chi_G(q)\ne0$ whenever $|q-1|>\Delta-1$. This is sharp: $K_{\Delta+1}\in\mathcal W_\Delta(\{K_{\Delta+1}-e\})$ and $\chi_{K_{\Delta+1}}(\Delta)=0$.

\end{namedthm}

Theorems C--E and their corollaries concern chromatic polynomials (all edges chromatic).

\begin{namedthm}{Theorem C}[exact subcubic SPQR brick reduction]
Let $\mathcal C$ be a family of 3-connected simple cubic graphs and let $\mathcal G_3(\mathcal C)$ be the class of simple graphs $G$ with $\Delta(G)\le3$ such that every R-node skeleton of the SPQR tree of every block of $G$ with at least three vertices belongs to $\mathcal C$. (See \S4. The R-node skeletons are the 3-connected members of Tutte's decomposition of the block into 3-connected components; the other members are polygons and bonds. For $\mathcal C$ = all 3-connected simple cubic graphs, $\mathcal G_3(\mathcal C)$ is the class of all simple subcubic graphs, by Lemma 4.1(3).) Let $q\in\mathbb C\setminus\{0,1\}$ and $\rho$ satisfy \[|\alpha_q|\le\rho\le\rho^\star_3,\qquad (|\alpha_q|,\rho)\ne(\rho^\star_3,\rho^\star_3),\] and put $I_\rho(q):=\{1,\alpha_q\}\cup\mathbb D\big(0,|\alpha_q|^2/\rho\big)$. Suppose that for every $B\in\mathcal C$, every edge $e_0=st\in E(B)$ and every assignment $(t_e)_{e\in E(B)\setminus e_0}$ with all $t_e\in I_\rho(q)$, the skeleton sums of Lemma 1.1 for the 2-terminal graph $(B-e_0,s,t)$ satisfy \begin{gather*}
\Sigma_{B-e_0}\big(q;(\alpha t_e)_e\big)\ne0\\
\text{and}\quad \left|\frac{\Sigma'_{B-e_0}(q;(\alpha t_e)_e)}{\Sigma_{B-e_0}(q;(\alpha t_e)_e)}\right|<\frac1\rho. \tag{0.2}
\end{gather*} Then $\chi_G(q)\ne0$ for every $G\in\mathcal G_3(\mathcal C)$ (and hence also for every loopless graph with parallel edges and $\Delta\le3$ whose underlying simple graph belongs to $\mathcal G_3(\mathcal C)$, as parallel edges change neither $\chi_G$ nor the validity of $\Delta\le3$). The two extreme choices of $\rho$ are:

- **Version I** ($\rho=|\alpha_q|$; any $q$ with $|q-1|>1/\rho^\star_3$): inputs $t_e\in\{1,\alpha_q\}\cup\mathbb D(0,|\alpha_q|)$; required: $\Sigma_{B-e_0}\ne0$ and $|\Sigma'_{B-e_0}/\Sigma_{B-e_0}|<|q-1|$.

- **Version II** ($\rho=\tfrac12$; any $q$ with $|q-1|\ge2$, including the boundary $|q-1|=2$ since $\tfrac12<\rho^\star_3$): inputs $t_e\in\{1,\alpha_q\}\cup\mathbb D(0,2|\alpha_q|^2)$; required: $\Sigma_{B-e_0}\ne0$ and $|\Sigma'_{B-e_0}/\Sigma_{B-e_0}|<2$.

\end{namedthm}

(By Corollary 1.2(5), (0.2) says: with the edge weights $v_e=-\frac q{q-1}\frac{t_e}{1-\alpha t_e}$, $Z_{B-e_0}(q,\mathbf v)\ne0$ and $|t_{B-e_0}(q,\mathbf v)|<1/\rho$.)

\begin{namedthm}{Theorem D}[weighted Wheatstone bridge]
Let $\mathsf W=K_4-e_0$ with terminals the ends of $e_0$. For every $q$ with $\operatorname{Re}q>3$ and every $(t_1,\dots,t_5)\in\big(\{1\}\cup\overline{\mathbb D}(0,\tfrac12)\big)^5$, \begin{gather*}
\Sigma_{\mathsf W}(q;\alpha\mathbf t)\ne0\\
\text{and}\quad \left|\frac{\Sigma'_{\mathsf W}(q;\alpha\mathbf t)}{\Sigma_{\mathsf W}(q;\alpha\mathbf t)}\right|<2 .
\end{gather*}

\end{namedthm}

\begin{namedthm}{Corollary D1}[subcubic graphs whose 3-connected components are $K_4$]
Let $G\in\mathcal G_3(\{K_4\})$, i.e.~let $G$ be a simple graph with $\Delta(G)\le3$ such that every R-node skeleton of the SPQR tree of every block of $G$ is $K_4$. Then $\chi_G(q)\ne0$ for $\operatorname{Re}q>3$. The half-plane cannot be enlarged to contain $q=3$ ($\chi_{K_4}(3)=0$). (In such a graph each $K_4$ of the decomposition has all six of its edges replaced simultaneously by 2-terminal graphs of type $(1,1)$ --- by Lemma 4.1(3): the five children of the R-node, and the rest of the block along the reference edge --- and these gadgets are themselves composed of edges by series and parallel compositions and further $K_4$'s of the same kind. Blocks without R-nodes are series--parallel. The same holds for loopless graphs with parallel edges and $\Delta\le3$ whose underlying simple graph is in $\mathcal G_3(\{K_4\})$, since parallel edges change neither $\chi_G$ nor the degree bound.)

\end{namedthm}

\begin{namedthm}{Theorem E}[prisms and Möbius ladders]
For $L\ge3$ let $P_L=C_L\,\square\,K_2$ be the prism and $M_{2L}$ the Möbius ladder on $2L$ vertices ($M_6=K_{3,3}$). For every $B\in\{P_L,M_{2L}\}$, every edge $e$ of $B$ (rung or rail) and every $q$ with $\operatorname{Re}q\ge3$, \[\chi_{B-e}(q)\ne0,\qquad\chi_B(q)\ne0,\qquad |t_{B-e}(q)|<\frac32<2,\] where $B-e$ is the 2-terminal graph whose terminals are the ends of $e$.

\end{namedthm}

\begin{namedthm}{Corollary E1}
Let $\mathcal B_{\rm PM}:=\{K_4-e\}\cup\{P_L-e,\ M_{2L}-e:\ L\ge3,\ e\in E\}$. Then $\chi_G(q)\ne0$ for all $G\in\mathcal W_3(\mathcal B_{\rm PM})$ and all $\operatorname{Re}q>3$. (The point $q=3$ has to be excluded, as $K_4\in\mathcal W_3(\mathcal B_{\rm PM})$.)

\end{namedthm}

### Proof architecture

Every 2-terminal weighted graph $F$ has a *transmissivity* $t_F(q)$ (\S1), normalised so that a chromatic edge has $t=1$. Series composition multiplies transmissivities, $t=\alpha t_1t_2$; parallel composition multiplies $\mu(t)=\frac{1-t}{1-\alpha t}$ (which is $1+v$ for an edge of weight $v$); and $Z_{F_1\parallel F_2}(q)=0$ if and only if $\alpha t_1t_2=1$. Royle and Sokal \cite{RS}, who bounded the zeros for series--parallel graphs of bounded *maxmaxflow*, control such a system by ``point + disc'' sets $\{1\}\cup\overline{\mathbb D}(0,R)$ in the $t$-plane and by the associative majorant $P_\rho(r_1,r_2)=\frac{r_1+r_2+(1+\rho)r_1r_2}{1-\rho r_1r_2}$ of the parallel law, which the coordinate $\Phi_\rho(r)=\frac{1+r}{1+\rho r}$ turns into multiplication (Lemma 2.1).

To exploit the maximum *degree* instead, the radius has to depend on the degrees $a$ and $b$ of *both* terminals, and the choice that works is the **geometric mean** $R_{a,b}=\sqrt{r_ar_b}$ of two one-sided radii $r_a=\Phi_\rho^{-1}(e^{z_a})$ with $z_a$ superadditive: the series law holds because $\rho\le r_a\le1/\rho$, and the parallel law holds because $P_\rho$ is *log-convex in log-coordinates*, by Cauchy--Schwarz (Lemma 2.2).

One induction (Proposition 3.1, Figure~(fig:induction)) then proves Theorems A, A$'$ and B. The threshold $\rho^\star_\Delta$ is the point where $\Delta-1$ parallel strands of radius $\rho$ reach radius $1/\rho$, and it is the exact threshold of the weighted statement (Propositions 3.3 and 3.3$'$). Antiferromagnetic edges are absorbed, as in \cite[\S7]{RS}, by replacing the point $\{1\}$ by a ``stalk'' (Lemma 2.6).

The second half of the paper treats subcubic graphs that are not series--parallel. In a 2-connected subcubic graph every R-node of the SPQR tree has a cubic skeleton, and all its children have type $(1,1)$ (Lemma 4.1). Such a child acts on its skeleton edge like a single edge with transmissivity in a small explicit set, so the induction of \S3 runs through the SPQR tree as soon as each cubic skeleton satisfies the brick condition (0.2) (Theorem C). Theorem D checks (0.2) for $K_4$ by deletion--contraction of the middle edge of the Wheatstone bridge (\S5), and Theorem E proves the chromatic brick bound $|t_{B-e}|<\frac32$ for prisms and M\"obius ladders through a flow-sector transfer matrix (\S6); this does not verify (0.2) for them, and gives Corollary E1 for series--parallel compositions of these bricks.

\begin{figure}[ht]
\centering
\begin{tikzpicture}[node distance=7mm and 6mm, box/.style={draw=blue!45!black,rounded corners,align=center,inner sep=4pt,font=\small,fill=blue!4}, >={Stealth[length=2mm]}]
\node[box] (leaf) {edges\\ certified leaves, type $(1,1)$};
\node[box,right=of leaf] (cert) {certified $F$ of type $(a,b)$\\ $t_F\in\mathcal T_{a,b}\supseteq\{1\}\cup\overline{\mathbb D}(0,\sqrt{r_ar_b})$};
\node[box,right=of cert] (close) {closing $F\parallel e$\\ $|\alpha t_Ft_e|<1\Rightarrow Z\ne0$};
\node[box,below=14mm of cert,xshift=-34mm] (ser) {series $F_1\bowtie F_2$: $t=\alpha t_1t_2$\\ uses $\rho\le r_a\le 1/\rho$};
\node[box,below=14mm of cert,xshift=34mm] (par) {parallel $F_1\parallel F_2$: $\mu(t)=\mu(t_1)\mu(t_2)$\\ uses log-convexity};
\draw[->] (leaf) -- (cert);
\draw[->] (cert) -- (close);
\draw[->] ([xshift=-14mm]cert.south) to[bend right=15] ([xshift=-8mm]ser.north);
\draw[->] ([xshift=8mm]ser.north) to[bend right=15] ([xshift=-6mm]cert.south);
\draw[->] ([xshift=14mm]cert.south) to[bend left=15] ([xshift=8mm]par.north);
\draw[->] ([xshift=-8mm]par.north) to[bend left=15] ([xshift=6mm]cert.south);
\end{tikzpicture}
\caption{The master induction (Proposition 3.1 and Lemma 3.2). Two certified graphs $F_1,F_2$ go down to a composition step and the composite comes back certified: series and parallel compositions of certified graphs are certified, provided the composite has terminal degrees at most $\Delta-1$; one final parallel edge closes the block. Without (AF) edges, $\mathcal T_{a,b}=\{1\}\cup\overline{\mathbb D}(0,\sqrt{r_ar_b})$; with (AF) edges the point $\{1\}$ is replaced by the stalk of Lemma 2.6.}

\end{figure}

**Credit to Royle and Sokal.** The method is that of \cite{RS}, which also treats real antiferromagnetic weights \cite[Theorems 1.5 and 7.1]{RS} and series--parallel compositions of $K_2$ and the Wheatstone bridge \cite[Theorems 1.6 and 8.2]{RS}; their compositions of base graphs \cite[Theorem 8.1]{RS} are the model for our Theorem B. The individual tools we take from \cite{RS} are credited where they are used (Lemmas 2.1 and 2.6, Remark 3.4). Our $\rho^\star_\Delta$, defined by (0.1), is not the number $\rho^\star_\Lambda$ of \cite[Theorem 5.1]{RS}.

**Sharpness and the stronger statements of \cite{BHSW**.} Let $\mathcal R_k$ be the supremum of $|z-1|$ over the chromatic roots of series--parallel graphs of maximum degree $k$, and let $\rho^{(2,k)}$ be the largest value of $|z-1|$ among the chromatic roots of $K_{2,k}$. Then $\rho^{(2,k)}\le\mathcal R_k\le1/\rho^\star_k$, and both bounds are $(1+o(1))k/\ln k$.

Right after Conjecture 6.1, \cite{BHSW} state a stronger conjecture (a) and a stronger possibility (b). (a) ``More strongly, we conjecture that the chromatic roots lie in the same disc $|z-1|\le\mathscr R^{(2,k)}$ that we have established in Theorem 3.2 for generalized theta graphs'', where $\mathscr R^{(2,k)}$ is the root in $(1,\infty)$ of $(R/(R-1))^k=R$. Theorem A gives this for $k\in\{3,4,5\}$: there $\big(\frac{k-1}{k-2}\big)^k>k-1$ (namely $8>2$, $\frac{81}{16}>3$, $\frac{1024}{243}>4$), hence $\mathscr R^{(2,k)}>k-1>1/\rho^\star_k$, because $(R/(R-1))^k-R$ is strictly decreasing on $(1,\infty)$. Numerically $1/\rho^\star_k<\mathscr R^{(2,k)}$ holds for $3\le k\le16$ and fails for $17\le k\le10^4$ ($1.839<3.148$ at $k=3$, but $33.28>29.93$ at $k=100$), so (a) remains open for large $k$.

(b) ``it is quite possible that among series-parallel graphs the worst case is always the generalized theta graph $\Theta^{(2,k)}\simeq K_{2,k}$, so that the roots lie in the disc $|z-1|\le\rho^{(2,k)}$'', i.e.~$\mathcal R_k=\rho^{(2,k)}$. **This is false for every $k\ge3$** (Remark 3.4): for all large $m$, a ring of $m$ copies of $K_{2,k-1}$ --- a series--parallel graph of maximum degree $k$ --- has a chromatic root with $|z-1|>\rho^{(2,k)}$. We do not know $\mathcal R_k$ for any $k\ge3$.

## Transmissivity and the substitution lemma

A **2-terminal graph** $(F,s,t)$ is a weighted graph $F$ with two distinct distinguished vertices, its *terminals*; its **type** is $(a,b)=(\deg_Fs,\deg_Ft)$. Let $F/st$ be the weighted graph obtained by identifying $s$ with $t$ (edges joining $s$ and $t$ become loops; the formula defining $Z$ and the identity (0.0) are valid for graphs with loops), and put \begin{gather*}
Z^{\rm same}_F:=Z_{F/st},\\
Z^{\rm dif}_F:=Z_F-Z^{\rm same}_F,\\
N_F:=Z^{\rm dif}_F-(q-1)Z^{\rm same}_F ,
\end{gather*} all of them polynomials in $q$ (and in the weights). By (0.0), for a positive integer $q$, $Z^{\rm same}_F(q)$, resp. $Z^{\rm dif}_F(q)$, is the sum of the weights $\prod_e(1+v_e[\sigma(x_e)=\sigma(y_e)])$ over the maps $\sigma:V(F)\to\{1,\dots,q\}$ with $\sigma(s)=\sigma(t)$, resp. $\sigma(s)\ne\sigma(t)$; for chromatic weights these are the numbers of proper $q$-colourings giving $s$ and $t$ the same colour, resp. different colours, and $Z^{\rm dif}_F=\chi_{F+st}$, where $F+st$ is $F$ with one new edge $st$. For $q\in\mathbb C\setminus\{0,1\}$ with $Z_F(q)\ne0$ the **transmissivity** is \begin{gather*}
t_F(q):=\frac{N_F(q)}{Z_F(q)}=1-q\,\frac{Z^{\rm same}_F(q)}{Z_F(q)},\\
\text{so that}\quad Z^{\rm same}_F=\frac{1-t_F}q\,Z_F,\\
Z^{\rm dif}_F=\frac{q-1}q\,(1-\alpha t_F)\,Z_F. \tag{1.1}
\end{gather*} (The last identity: $Z^{\rm dif}=Z-Z^{\rm same}=\frac{q-1+t}qZ$ and $q-1+t=(q-1)(1-\alpha t)$.) Both $Z_F$ and $t_F$ are unchanged when the two terminals are swapped.

*Compositions.* The **series composition** $F_1\bowtie F_2$ identifies $t_1$ with $s_2$ and has terminals $s_1,t_2$; the **parallel composition** $F_1\parallel F_2$ identifies $s_1$ with $s_2$ and $t_1$ with $t_2$. More generally, let $(S,s,t)$ be a 2-terminal graph (a *skeleton*; its own weights play no role) and let $(F_e,s_e,t_e)$, $e=x_ey_e\in E(S)$, be 2-terminal graphs. $S[\mathbf F]$ denotes the 2-terminal graph with terminals $s,t$ obtained by replacing every edge $e$ of $S$ by a copy of $F_e$, with $s_e$ glued to $x_e$ and $t_e$ to $y_e$ (the copies are otherwise disjoint). Series and parallel composition are the cases $S=$ path $s\,m\,t$ and $S=$ two parallel edges $st$.

*Flow polynomials.* For a graph $H$ let $\mathrm{Fl}_H(q)$ be its flow polynomial: for every integer $q\ge2$, $\mathrm{Fl}_H(q)$ is the number of nowhere-zero $\mathbb Z_q$-flows of $H$ (for any fixed orientation), and this number is a polynomial in $q$ \cite{Tutte54}. We use: $\mathrm{Fl}_H=1$ if $H$ has no edges; $\mathrm{Fl}_H=0$ if $H$ has a bridge; $\mathrm{Fl}=q-1$ for a cycle; $\mathrm{Fl}=(q-1)(q-2)$ for a theta graph (two vertices joined by three internally disjoint paths: the three path-values are nonzero with sum $0$); and $\mathrm{Fl}_{K_4}=(q-1)(q-2)(q-3)$ ($K_4$ is planar and self-dual, so $\mathrm{Fl}_{K_4}=\chi_{K_4}/q$). For $A\subseteq E(S)$ write $\mathrm{Fl}_A$ for the flow polynomial of the spanning subgraph $(V(S),A)$ and $\mathrm{Fl}_{A+st}$ for that of $(V(S),A)$ with one new edge $st$ added. For $\boldsymbol\tau=(\tau_e)_{e\in E(S)}\in\mathbb C^{E(S)}$ define the **skeleton sums** \begin{gather*}
\Sigma_S(q;\boldsymbol\tau):=\sum_{A\subseteq E(S)}\mathrm{Fl}_A(q)\prod_{e\in A}\tau_e,\\
\Sigma'_S(q;\boldsymbol\tau):=\sum_{A\subseteq E(S)}\mathrm{Fl}_{A+st}(q)\prod_{e\in A}\tau_e .
\end{gather*}

\begin{namedthm}{Lemma 1.1}[Fourier/flow substitution]
Let $(S,s,t)$ and $(F_e)_{e\in E(S)}$ be as above, let $q\in\mathbb C\setminus\{0,1\}$ with $Z_{F_e}(q)\ne0$ for all $e$, and put $\tau_e:=\alpha\,t_{F_e}(q)$. Then \[Z_{S[\mathbf F]}(q)=q^{|V(S)|}\prod_{e\in E(S)}\frac{Z_{F_e}(q)}{q^2}\cdot\Sigma_S(q;\boldsymbol\tau),\] and if $\Sigma_S(q;\boldsymbol\tau)\ne0$ then $Z_{S[\mathbf F]}(q)\ne0$ and \[t_{S[\mathbf F]}(q)=-\frac{\Sigma'_S(q;\boldsymbol\tau)}{\Sigma_S(q;\boldsymbol\tau)} .\]

\end{namedthm}

**Proof.** 
*Step 1 (integer $q\ge2$).* Identify the colours with $\mathbb Z_q$ and let $\omega=e^{2\pi i/q}$. For a 2-terminal graph $F$ let $W_F(c,c')$ be the sum of the weights $\prod_e(1+v_e[\sigma(x_e)=\sigma(y_e)])$ over the maps $\sigma:V(F)\to\mathbb Z_q$ with $\sigma(s)=c$, $\sigma(t)=c'$. By the symmetry of the colour set, $W_F(c,c')=f_F(c-c')$ with \[f_F(0)=\frac{Z^{\rm same}_F}q,\qquad f_F(d)=\frac{Z^{\rm dif}_F}{q(q-1)}\quad(d\ne0).\] Its Fourier coefficients $\widehat f_F(k):=q^{-1}\sum_{d}f_F(d)\omega^{-kd}$ are, using $\sum_{d\ne0}\omega^{-kd}=-1$ for $k\ne0$, \begin{gather*}
\widehat f_F(0)=\frac{Z^{\rm same}_F+Z^{\rm dif}_F}{q^2}=\frac{Z_F}{q^2},\\
\widehat f_F(k)=\frac{f_F(0)-f_F(1)}q=\frac{-N_F}{q^2(q-1)}\quad(k\ne0). \tag{1.2}
\end{gather*} A map $V(S[\mathbf F])\to\mathbb Z_q$ is a map $\sigma:V(S)\to\mathbb Z_q$ together with compatible maps on the copies of the $F_e$, and the weights multiply; so, inserting $f(d)=\sum_k\widehat f(k)\omega^{kd}$, \[Z_{S[\mathbf F]}(q)=\sum_\sigma\prod_ef_{F_e}\big(\sigma(x_e)-\sigma(y_e)\big)=\sum_{\mathbf k\in\mathbb Z_q^{E(S)}}\prod_e\widehat f_{F_e}(k_e)\prod_{v\in V(S)}\sum_{\sigma(v)\in\mathbb Z_q}\omega^{\sigma(v)(\partial\mathbf k)(v)},\] where $(\partial\mathbf k)(v)=\sum_{e:\,x_e=v}k_e-\sum_{e:\,y_e=v}k_e$. The inner sum is $q$ if $(\partial\mathbf k)(v)=0$ and $0$ otherwise, so only the $\mathbb Z_q$-flows $\mathbf k$ survive. Sorting the flows by their support $A=\{e:k_e\ne0\}$ --- there are $\mathrm{Fl}_A(q)$ flows with support exactly $A$ --- and using (1.2), \[Z_{S[\mathbf F]}(q)=q^{|V(S)|}\sum_{A\subseteq E(S)}\mathrm{Fl}_A(q)\prod_{e\in A}\frac{-N_{F_e}(q)}{q^2(q-1)}\prod_{e\notin A}\frac{Z_{F_e}(q)}{q^2}. \tag{1.3}\] $Z^{\rm dif}_{S[\mathbf F]}$ is the same sum with the extra factor $g(\sigma(s)-\sigma(t))$, $g(d)=[d\ne0]$, whose Fourier coefficients are $\widehat g(0)=\frac{q-1}q$, $\widehat g(k)=-\frac1q$ ($k\ne0$). Treating it as one more edge $st$, \[Z^{\rm dif}_{S[\mathbf F]}(q)=q^{|V(S)|}\sum_{A\subseteq E(S)}\Big(\frac{q-1}q\,\mathrm{Fl}_A(q)-\frac1q\,\mathrm{Fl}_{A+st}(q)\Big)\prod_{e\in A}\frac{-N_{F_e}(q)}{q^2(q-1)}\prod_{e\notin A}\frac{Z_{F_e}(q)}{q^2}. \tag{1.4}\] *Step 2 (all $q$).* For fixed weights, after multiplication by $(q^2(q-1))^{|E(S)|}q$, both sides of (1.3) and of (1.4) are polynomials in $q$ which agree at every integer $q\ge2$; hence (1.3) and (1.4) hold for every $q\in\mathbb C\setminus\{0,1\}$.

*Step 3.* If all $Z_{F_e}(q)\ne0$, then $N_{F_e}=t_{F_e}Z_{F_e}$ and $\frac{-N_{F_e}}{q^2(q-1)}=\frac{Z_{F_e}}{q^2}\tau_e$. So (1.3) is the first claim, and (1.4) reads $Z^{\rm dif}_{S[\mathbf F]}=C\big(\frac{q-1}q\Sigma_S-\frac1q\Sigma'_S\big)$ with $C=q^{|V(S)|}\prod_eZ_{F_e}/q^2\ne0$. Hence $Z^{\rm same}_{S[\mathbf F]}=Z-Z^{\rm dif}=\frac Cq(\Sigma_S+\Sigma'_S)$ and $t_{S[\mathbf F]}=1-qZ^{\rm same}/Z=-\Sigma'_S/\Sigma_S$.

Throughout the paper we write \begin{gather*}
\mu(t):=\frac{1-t}{1-\alpha t},\\
\text{so that}\quad 1-\alpha\mu(t)=\frac{1-\alpha}{1-\alpha t}\quad\text{and}\quad\mu(\mu(t))=t \tag{1.5}
\end{gather*} (for the last identity: $\mu(\mu(t))=\frac{(1-\alpha t)-(1-t)}{(1-\alpha t)-\alpha(1-t)}=\frac{(1-\alpha)t}{1-\alpha}$). Thus $\mu$ is a Möbius involution of the Riemann sphere with $\mu(0)=1$, $\mu(1)=0$, $\mu(1/\alpha)=\infty$ and $\mu(\infty)=1/\alpha$. By (1.1), $\mu(t_F)=(q-1)Z^{\rm same}_F/Z^{\rm dif}_F$.

\begin{namedthm}{Corollary 1.2}[edge, series, parallel, closing and Potts laws]
Let $q\in\mathbb C\setminus\{0,1\}$, and let $F_1,F_2$ be 2-terminal graphs with $Z_{F_i}(q)\ne0$ and $t_i:=t_{F_i}(q)$.

- **(Edge.)** For a single edge $e$ of weight $v$ (terminals: its ends): $Z_e=q(q+v)$ and, if $q+v\ne0$, \[t_e=t(v):=-\frac{(q-1)v}{q+v},\qquad \alpha\,t_e=\frac v{q+v},\qquad \mu(t_e)=1+v .\] In particular $Z_{K_2}=q(q-1)$ and $t_{K_2}=1$ for a chromatic edge.

- **(Series.)** $Z_{F_1\bowtie F_2}=Z_{F_1}Z_{F_2}/q\ne0$ and $t_{F_1\bowtie F_2}=\alpha\,t_1t_2$.

- **(Parallel.)** $Z_{F_1\parallel F_2}=(1-\alpha t_1t_2)\,Z_{F_1}Z_{F_2}/q^2$. If $1-\alpha t_1t_2\ne0$, then \begin{gather*}
t_{F_1\parallel F_2}=\frac{t_1+t_2-(1+\alpha)t_1t_2}{1-\alpha t_1t_2},\\
1-t_{F_1\parallel F_2}=\frac{(1-t_1)(1-t_2)}{1-\alpha t_1t_2},\\
1-\alpha t_{F_1\parallel F_2}=\frac{(1-\alpha t_1)(1-\alpha t_2)}{1-\alpha t_1t_2};
\end{gather*} in particular $t_{F_1\parallel F_2}=1$ if $t_2=1$. Moreover, if $\alpha t_1\ne1\ne\alpha t_2$, then \[(1-\alpha t_1)(1-\alpha t_2)\big(1-\alpha\,\mu(t_1)\mu(t_2)\big)=(1-\alpha)(1-\alpha t_1t_2), \tag{1.6}\] and if this number is not $0$, then $\mu(t_{F_1\parallel F_2})=\mu(t_1)\,\mu(t_2)$.

- **(Closing.)** $Z^{\rm dif}_{F_1}(q)=\frac{q-1}q(1-\alpha t_1)Z_{F_1}(q)$; for chromatic weights this is $\chi_{F_1+st}(q)$, so $\chi_{F_1+st}(q)\ne0$ if and only if $\alpha t_1\ne1$.

- **(Potts form of the skeleton sums.)** Let $(S,s,t)$ be a 2-terminal graph with weights $v_e\ne-q$ and put $\tau_e:=\frac{v_e}{q+v_e}$. Then \begin{gather*}
Z_S(q,\mathbf v)=q^{|V(S)|}\prod_{e\in E(S)}\frac{q+v_e}q\cdot\Sigma_S(q;\boldsymbol\tau),\\
\text{and}\quad t_S(q,\mathbf v)=-\frac{\Sigma'_S(q;\boldsymbol\tau)}{\Sigma_S(q;\boldsymbol\tau)}\quad\text{if }\Sigma_S(q;\boldsymbol\tau)\ne0 .
\end{gather*} Consequently, in Lemma 1.1, if $\alpha t_{F_e}\ne1$ for all $e$ and $v_e$ denotes the weight with $t(v_e)=t_{F_e}$, namely $v_e=-\frac q{q-1}\frac{t_{F_e}}{1-\alpha t_{F_e}}$, then $Z_{S[\mathbf F]}(q)\ne0$ if and only if $Z_S(q,\mathbf v)\ne0$ if and only if $\Sigma_S(q;\boldsymbol\tau)\ne0$, and in that case $t_{S[\mathbf F]}(q)=t_S(q,\mathbf v)$: substituting 2-terminal graphs into the edges of $S$ has the same effect as giving the edges of $S$ these weights.

\end{namedthm}

**Proof.** 

- The subsets $A=\emptyset$ and $A=\{e\}$ give $Z_e=q^2+qv$, and $e/st$ is a loop at one vertex, so $Z^{\rm same}_e=q(1+v)$. Hence $N_e=Z_e-qZ^{\rm same}_e=-q(q-1)v$, $t_e=-\frac{(q-1)v}{q+v}$, $\alpha t_e=\frac v{q+v}$, and $\mu(t_e)=(q-1)Z^{\rm same}_e/Z^{\rm dif}_e=\frac{(q-1)q(1+v)}{q(q-1)}=1+v$.

- For the path $s\,m\,t$ no nonempty edge set is bridgeless, so $\Sigma_S=1$; and $A+st$ is bridgeless only for $A=E(S)$ (a triangle), so $\Sigma'_S=(q-1)\tau_1\tau_2=-\alpha t_1t_2$. Lemma 1.1 gives $Z=q^3\frac{Z_1Z_2}{q^4}$ and $t=\alpha t_1t_2$.

- For two parallel edges, $\Sigma_S=1+(q-1)\tau_1\tau_2=1-\alpha t_1t_2$ (the 2-cycle), and $\Sigma'_S=(q-1)(\tau_1+\tau_2)+(q-1)(q-2)\tau_1\tau_2=-(t_1+t_2)+(1+\alpha)t_1t_2$ (two 2-cycles through $st$ and one theta graph; $(q-1)(q-2)\alpha^2=\frac{q-2}{q-1}=1+\alpha$). The other two forms follow from \begin{gather*}
1-\alpha t_1t_2-t_1-t_2+(1+\alpha)t_1t_2=(1-t_1)(1-t_2),\\
1-\alpha t_1t_2-\alpha(t_1+t_2)+\alpha(1+\alpha)t_1t_2=(1-\alpha t_1)(1-\alpha t_2).
\end{gather*} For (1.6): $(1-\alpha t_1)(1-\alpha t_2)\big(1-\alpha\mu(t_1)\mu(t_2)\big)=(1-\alpha t_1)(1-\alpha t_2)-\alpha(1-t_1)(1-t_2)=(1-\alpha)(1-\alpha t_1t_2)$; and dividing the second form by the third gives $\mu(t_{F_1\parallel F_2})=\mu(t_1)\mu(t_2)$.

- is (1.1).

- Apply Lemma 1.1 to the skeleton $S$ with $F_e:=$ the single edge $e$ with its weight $v_e$; then $S[\mathbf F]=S$, and by (1) $Z_{F_e}=q(q+v_e)\ne0$ and $\alpha t_{F_e}=\frac{v_e}{q+v_e}$. For the consequence, note that $t(v)=t_0$ has the unique solution $v=-\frac{qt_0}{q-1+t_0}=-\frac q{q-1}\frac{t_0}{1-\alpha t_0}$ when $\alpha t_0\ne1$, that $q+v=\frac q{1-\alpha t_0}\ne0$ for this $v$, and that $Z_{S[\mathbf F]}(q)$ and $Z_S(q,\mathbf v)$ are nonzero multiples of the same $\Sigma_S(q;\boldsymbol\tau)$, while $t_{S[\mathbf F]}$ and $t_S(q,\mathbf v)$ are computed from the same $\boldsymbol\tau$.

(The series and parallel laws are the classical reduction rules for the Potts model, see \cite[\S4.4--4.5]{Sokal} and \cite[\S2]{RS}: $\mu(t_F)=1+v_{\rm eff}$, where $v_{\rm eff}$ is the effective weight of $F$, and $\alpha t_F=\frac{v_{\rm eff}}{q+v_{\rm eff}}$ is the transmissivity of \cite{RS}.)

## The analytic core

Fix $\rho\in(0,1)$ and define \begin{gather*}
\Phi_\rho(r):=\frac{1+r}{1+\rho r}\quad(r\ge0),\\
P_\rho(r_1,r_2):=\frac{r_1+r_2+(1+\rho)r_1r_2}{1-\rho r_1r_2}\quad(r_1,r_2\ge0,\ \rho r_1r_2<1),
\end{gather*} \begin{gather*}
X_\rho:=\Phi_\rho(\rho)=\frac{1+\rho}{1+\rho^2},\\
Y_\rho:=\Phi_\rho(1/\rho)=\frac{1+\rho}{2\rho}.
\end{gather*}

\begin{namedthm}{Lemma 2.1}[majorant and Möbius linearisation]

- If $|\alpha|\le\rho$, $|t_1|\le r_1$, $|t_2|\le r_2$ and $\rho r_1r_2<1$, then $|1-\alpha t_1t_2|\ge1-\rho r_1r_2>0$ and $\left|\dfrac{t_1+t_2-(1+\alpha)t_1t_2}{1-\alpha t_1t_2}\right|\le P_\rho(r_1,r_2)$.

- $\Phi_\rho$ is a strictly increasing bijection $[0,\infty)\to[1,1/\rho)$ with inverse $\Phi_\rho^{-1}(Z)=\dfrac{Z-1}{1-\rho Z}$.

- For $r_1,r_2\ge0$: $\rho r_1r_2<1$ if and only if $\Phi_\rho(r_1)\Phi_\rho(r_2)<1/\rho$, and in that case $\Phi_\rho\big(P_\rho(r_1,r_2)\big)=\Phi_\rho(r_1)\Phi_\rho(r_2)$. In particular $P_\rho$ is strictly increasing in each variable.

- $1<X_\rho<Y_\rho<1/\rho$, $\ \Phi_\rho^{-1}(X_\rho)=\rho$, $\ \Phi_\rho^{-1}(Y_\rho)=1/\rho$, and $X_\rho Y_\rho<1/\rho$.

\end{namedthm}

**Proof.** 

- Triangle inequality, with $|1+\alpha|\le1+\rho$.

- $\Phi_\rho'(r)=\frac{1-\rho}{(1+\rho r)^2}>0$, $\Phi_\rho(0)=1$, $\Phi_\rho(r)\to1/\rho$; solve $Z=\frac{1+r}{1+\rho r}$ for $r$.

- From $(1+\rho r_1)(1+\rho r_2)-\rho(1+r_1)(1+r_2)=(1-\rho)(1-\rho r_1r_2)$, \[\frac1\rho-\Phi_\rho(r_1)\Phi_\rho(r_2)=\frac{(1-\rho)(1-\rho r_1r_2)}{\rho(1+\rho r_1)(1+\rho r_2)},\] which has the sign of $1-\rho r_1r_2$. Next, $1+P_\rho=\frac{(1+r_1)(1+r_2)}{1-\rho r_1r_2}$ and $1+\rho P_\rho=\frac{(1+\rho r_1)(1+\rho r_2)}{1-\rho r_1r_2}$; divide. Monotonicity follows from (2).

- $X_\rho-1=\frac{\rho(1-\rho)}{1+\rho^2}>0$; $\frac{Y_\rho}{X_\rho}=\frac{1+\rho^2}{2\rho}>1$; $\frac1\rho-Y_\rho=\frac{1-\rho}{2\rho}>0$; the two values of $\Phi_\rho^{-1}$ are the definitions of $X_\rho,Y_\rho$; and $\frac1\rho-X_\rho Y_\rho=\frac{2(1+\rho^2)-(1+\rho)^2}{2\rho(1+\rho^2)}=\frac{(1-\rho)^2}{2\rho(1+\rho^2)}>0$.

(Lemma 2.1 is due to Royle and Sokal. Their transmissivity is $\alpha t$ \cite[\S2.2]{RS}, and for $\rho=|\alpha|=1/|q-1|$ the majorant $P_\rho$ is their bound $F_q$ for the parallel law \cite[\S5]{RS} written in our normalisation: $P_\rho(r_1,r_2)=\rho^{-1}F_q(\rho r_1,\rho r_2)$. The associativity of such functions is \cite[Lemma 5.3]{RS} (with Corollary 5.4 and the explicit iterate in Lemma 5.5), and their conjugacy to multiplication by a Möbius change of variable is Remark 2 after \cite[Lemma 5.5]{RS}, where $f(x)=(1+\rho^{-1}x)/(1+x)$; thus $\Phi_\rho(r)=f(\rho r)$, and part (3) is that remark. The only difference is that here $\rho\ge|\alpha|$ is a free parameter, which the graded radii of Definition 2.4 need.)

\begin{namedthm}{Lemma 2.2}[log-convexity of the parallel majorant]
Let $x,y,z,w\ge0$ with $\rho xz<1$ and $\rho yw<1$. Then $\rho\sqrt{xy}\sqrt{zw}<1$ and \[P_\rho\big(\sqrt{xy},\sqrt{zw}\big)\le\sqrt{P_\rho(x,z)\,P_\rho(y,w)} .\]

\end{namedthm}

**Proof.** 
Write $P_\rho=\mathcal N/\mathcal D$ with $\mathcal N(r_1,r_2)=r_1+r_2+(1+\rho)r_1r_2$ and $\mathcal D(r_1,r_2)=1-\rho r_1r_2$. By the Cauchy--Schwarz inequality for the vectors $(\sqrt x,\sqrt z,\sqrt{(1+\rho)xz})$ and $(\sqrt y,\allowbreak\sqrt w,\allowbreak\sqrt{(1+\rho)yw})$, \[\mathcal N(\sqrt{xy},\sqrt{zw})=\sqrt x\sqrt y+\sqrt z\sqrt w+\sqrt{(1+\rho)xz}\sqrt{(1+\rho)yw}\le\sqrt{\mathcal N(x,z)\,\mathcal N(y,w)} .\] Put $a=\rho xz$ and $b=\rho yw$, both in $[0,1)$. Then $\mathcal D(\sqrt{xy},\sqrt{zw})=1-\sqrt{ab}>0$ and \[(1-\sqrt{ab})^2-(1-a)(1-b)=a+b-2\sqrt{ab}=(\sqrt a-\sqrt b)^2\ge0,\] so $\mathcal D(\sqrt{xy},\sqrt{zw})\ge\sqrt{\mathcal D(x,z)\mathcal D(y,w)}>0$. Divide.

(Conceptually: $P_\rho(r_1,r_2)=\mathcal N(r_1,r_2)\sum_{k\ge0}\rho^kr_1^kr_2^k$ is a power series with nonnegative coefficients, and every such series $g$ satisfies $g(\sqrt{xy},\sqrt{zw})\le\sqrt{g(x,z)g(y,w)}$ by Cauchy--Schwarz.)

\begin{namedthm}{Lemma 2.3}[the threshold $\rho^\star_\Delta$]
For an integer $\Delta\ge3$ and $\rho\in(0,1]$ let \[\psi_\Delta(\rho):=(\Delta-1)\ln X_\rho-\ln Y_\rho=\ln\frac{2\rho}{1+\rho}+(\Delta-1)\ln\frac{1+\rho}{1+\rho^2}.\]

- $\psi_\Delta$ has exactly one zero $\rho^\star_\Delta$ in $(0,1)$; $\psi_\Delta<0$ on $(0,\rho^\star_\Delta)$ and $\psi_\Delta>0$ on $(\rho^\star_\Delta,1)$. Thus $\rho^\star_\Delta$ is the unique solution of (0.1) in $(0,1)$, and for $\rho\in(0,1)$: $X_\rho^{\Delta-1}\le Y_\rho$ if and only if $\rho\le\rho^\star_\Delta$.

- $1/\rho^\star_\Delta<\Delta-1$.

- $1/\rho^\star_\Delta<\dfrac{\Delta-1}{W((\Delta-1)/2)}$, and $\dfrac{\Delta-1}{W((\Delta-1)/2)}=(1+o(1))\dfrac\Delta{\ln\Delta}$ as $\Delta\to\infty$.

- $1/\rho^\star_3$ is the real root of $x^3-x^2-x-1$.

- For every integer $k\ge3$: $\dfrac1{\rho^\star_k}<\dfrac{2(k-1)}{\ln k}<\dfrac{2k}{\ln k}$.

\end{namedthm}

**Proof.** 

- On $(0,1)$, \begin{gather*}
\Big(\ln\frac{2\rho}{1+\rho}\Big)''=-\frac1{\rho^2}+\frac1{(1+\rho)^2}<0,\\
\Big(\ln\frac{1+\rho}{1+\rho^2}\Big)''=-\frac1{(1+\rho)^2}-\frac{2(1-\rho^2)}{(1+\rho^2)^2}<0,
\end{gather*} so $\psi_\Delta$ is strictly concave on $(0,1]$. Moreover $\psi_\Delta(\rho)\to-\infty$ as $\rho\to0^+$, $\psi_\Delta(1)=0$ and $\psi_\Delta'(1)=\frac12+(\Delta-1)(\frac12-1)=-\frac{\Delta-2}2<0$, so $\psi_\Delta>0$ just below $1$. By the intermediate value theorem there is a zero in $(0,1)$; a strictly concave function has at most two zeros, and $1$ is one of them. The sign pattern follows.

- By (1) it suffices to show $\psi_\Delta(\rho_0)<0$ for $\rho_0=\frac1{\Delta-1}\in(0,1)$, i.e.~$X_{\rho_0}^{\Delta-1}<Y_{\rho_0}=\frac\Delta2$. For $\Delta=3$: $X=\frac65$ and $(\frac65)^2=\frac{36}{25}<\frac32$. For $\Delta=4$: $X=\frac65$ and $(\frac65)^3=\frac{216}{125}<2$. For $\Delta=5$: $X=\frac{20}{17}$ and $(\frac{20}{17})^4=\frac{160000}{83521}<2<\frac52$. For $\Delta\ge6$: $X_{\rho_0}<1+\rho_0$, so $X_{\rho_0}^{\Delta-1}<(1+\frac1{\Delta-1})^{\Delta-1}<e<3\le\frac\Delta2$.

- Let $x=\frac{\Delta-1}2$ and $\rho_1=\frac{W(x)}{\Delta-1}$. Since $W(x)<x$, $\rho_1<\frac12$. Dropping the negative terms $-\ln(1+\rho_1)$ and $-(\Delta-1)\ln(1+\rho_1^2)$ and using $\ln(1+\rho_1)<\rho_1$, \[\psi_\Delta(\rho_1)<\ln(2\rho_1)+(\Delta-1)\rho_1=\ln\frac{W(x)}x+W(x)=0 ,\] so $\rho_1<\rho^\star_\Delta$. For the asymptotics: if $x\ge e$ then $W(x)\ge1$, hence $e^{W(x)}=x/W(x)\le x$, i.e.~$W(x)\le\ln x$, and then $e^{W(x)}=x/W(x)\ge x/\ln x$, i.e. \[\ln x-\ln\ln x\le W(x)\le\ln x\qquad(x\ge e). \tag{2.1}\] Hence $W(x)/\ln x\to1$ and $\frac{\Delta-1}{W((\Delta-1)/2)}=(1+o(1))\frac\Delta{\ln\Delta}$.

- For $\Delta=3$, (0.1) reads $2\rho(1+\rho)=(1+\rho^2)^2$, i.e.~$0=\rho^4-2\rho+1=(1-\rho)(1-\rho-\rho^2-\rho^3)$; with $x=1/\rho$ the second factor is $x^3-x^2-x-1$ (up to the factor $\rho^3$).

- For real $k>1$ one has $\sqrt k\,\ln k<k-1$: with $u:=\sqrt k>1$, the function $g(u):=u-u^{-1}-2\ln u$ satisfies $g(1)=0$ and $g'(u)=(1-u^{-1})^2>0$ (equivalently, the logarithmic mean $(k-1)/\ln k$ exceeds the geometric mean $\sqrt k$). Put $\rho_2:=\frac{\ln k}{2(k-1)}\in(0,1)$. As in (3), dropping $-\ln(1+\rho_2)$ and $-(k-1)\ln(1+\rho_2^2)$ and using $\ln(1+\rho_2)<\rho_2$, \[\psi_k(\rho_2)<\ln(2\rho_2)+(k-1)\rho_2=\ln\frac{\ln k}{k-1}+\tfrac12\ln k=\ln\frac{\sqrt k\,\ln k}{k-1}<0,\] so $\rho_2<\rho^\star_k$ by (1).

\begin{nameddef}{Definition 2.4}[geometric-mean radii]
Let $\Delta\ge3$ and $\rho\in(0,\rho^\star_\Delta]$. For $a\in\{1,\dots,\Delta-1\}$ put \begin{gather*}
z_a:=\ln X_\rho+(a-1)\,c,\quad c:=\frac{\ln Y_\rho-\ln X_\rho}{\Delta-2}>0;\\
r_a:=\Phi_\rho^{-1}(e^{z_a});\\
R_{a,b}=R_{a,b}(\rho):=\sqrt{r_ar_b}.
\end{gather*} ($z_a$ interpolates linearly between $z_1=\ln X_\rho$ and $z_{\Delta-1}=\ln Y_\rho$, and $r_a$ is well defined by Lemma 2.1(2),(4).) For $\Delta=3$: $(R_{1,1},R_{1,2},R_{2,2})=(\rho,1,1/\rho)$. For $\rho=\rho^\star_\Delta$: $c=\ln X_\rho$, so $z_a=a\ln X_\rho$ and $r_a=\Phi_\rho^{-1}(X_\rho^a)$ is the majorant radius of $a$ parallel strands of radius $\rho$.

\end{nameddef}

\begin{namedthm}{Lemma 2.5}[properties of the radii]
Let $\Delta\ge3$, $\rho\in(0,\rho^\star_\Delta]$, and let all indices below lie in $\{1,\dots,\Delta-1\}$.

- **(Range.)** $\rho=r_1<r_2<\dots<r_{\Delta-1}=1/\rho$. Hence $\rho\le R_{a,b}\le1/\rho$, with $R_{a,b}=1/\rho$ only for $a=b=\Delta-1$; and \[\max(1,R_{a,b})\le\min\big(\sqrt{r_a/\rho},\ \sqrt{r_b/\rho}\big). \tag{2.2}\]

- **(Series.)** If $0\le x_1\le\max(1,R_{a,b'})$ and $0\le x_2\le\max(1,R_{a',b})$, then $\rho x_1x_2\le R_{a,b}$ and $\rho x_1x_2\le\sqrt{r_{b'}r_{a'}}$. In particular $\rho x_1x_2<1/\rho$ unless $b'=a'=\Delta-1$. (No relation between $b'$ and $a'$ is required.)

- **(Parallel.)** If $a_1+a_2\le\Delta-1$ and $b_1+b_2\le\Delta-1$, then $\rho R_{a_1,b_1}R_{a_2,b_2}<1$ and \[P_\rho\big(R_{a_1,b_1},R_{a_2,b_2}\big)\le R_{a_1+a_2,\,b_1+b_2} .\]

- **(Top.)** If $a_1+a_2\le\Delta$ and $b_1+b_2\le\Delta$, then $\rho R_{a_1,b_1}R_{a_2,b_2}<1$.

\end{namedthm}

**Proof.** 

- $c>0$ and Lemma 2.1(2),(4). For (2.2): $1\le\sqrt{r_a/\rho}$ because $r_a\ge\rho$, and $\sqrt{r_ar_b}\le\sqrt{r_a/\rho}$ because $r_b\le1/\rho$; symmetrically in $b$.

- By (2.2), $x_1\le\sqrt{r_a/\rho}$ and $x_2\le\sqrt{r_b/\rho}$, so $\rho x_1x_2\le\sqrt{r_ar_b}$. Also by (2.2), $x_1\le\sqrt{r_{b'}/\rho}$ and $x_2\le\sqrt{r_{a'}/\rho}$, so $\rho x_1x_2\le\sqrt{r_{b'}r_{a'}}$, which is $<1/\rho$ unless $r_{b'}=r_{a'}=1/\rho$.

- Since $z_{a_1}+z_{a_2}=2\ln X_\rho+(a_1+a_2-2)c=z_{a_1+a_2}+(\ln X_\rho-c)$ and \begin{gather*}
\ln X_\rho-c=\frac{(\Delta-1)\ln X_\rho-\ln Y_\rho}{\Delta-2}=\frac{\psi_\Delta(\rho)}{\Delta-2}\le0\\
(\rho\le\rho^\star_\Delta,\ \text{Lemma 2.3(1)}),
\end{gather*} we get $\Phi_\rho(r_{a_1})\Phi_\rho(r_{a_2})=e^{z_{a_1}+z_{a_2}}\le e^{z_{a_1+a_2}}=\Phi_\rho(r_{a_1+a_2})\le Y_\rho<1/\rho$. By Lemma 2.1(3), $\rho r_{a_1}r_{a_2}<1$ and $P_\rho(r_{a_1},r_{a_2})\le r_{a_1+a_2}$. The same holds for $b_1,b_2$. Now apply Lemma 2.2 with $x=r_{a_1}$, $y=r_{b_1}$, $z=r_{a_2}$, $w=r_{b_2}$: \begin{gather*}
\rho R_{a_1,b_1}R_{a_2,b_2}<1,\\
P_\rho(R_{a_1,b_1},R_{a_2,b_2})\le\sqrt{P_\rho(r_{a_1},r_{a_2})\,P_\rho(r_{b_1},r_{b_2})}\le\sqrt{r_{a_1+a_2}\,r_{b_1+b_2}} .
\end{gather*}

- $z_{a_1}+z_{a_2}\le2\ln X_\rho+(\Delta-2)c=\ln(X_\rho Y_\rho)<\ln(1/\rho)$ by Lemma 2.1(4), so $\rho r_{a_1}r_{a_2}<1$ by Lemma 2.1(3); likewise $\rho r_{b_1}r_{b_2}<1$. Hence $\rho R_{a_1,b_1}R_{a_2,b_2}=\sqrt{\rho r_{a_1}r_{a_2}\cdot\rho r_{b_1}r_{b_2}}<1$.

\begin{namedthm}{Lemma 2.6}[the antiferromagnetic stalk]
Let $\alpha\in\mathbb C$ with $|\alpha|<1$ and let $\mu$ be as in (1.5). For $\lambda\in[0,1]$ and $s\in\mathbb C$ with $|\alpha s|<1$ put \[\lambda\star s:=\mu\big(\lambda\,\mu(s)\big).\] Then $\lambda\star s$ is a complex number (not $\infty$) and \[|\lambda\star s|\le\max(1,|s|);\qquad\text{moreover}\quad 1\star s=s,\quad 0\star s=1 .\]

\end{namedthm}

**Proof.** 
$1\star s=\mu(\mu(s))=s$ and $0\star s=\mu(0)=1$. Let $R:=\max(1,|s|)$, so $|\alpha|R<1$. The closed disc $\overline{\mathbb D}(0,R)$ does not contain the pole $1/\alpha$ of the Möbius transformation $\mu$ (if $\alpha=0$, $\mu$ is affine), so $K:=\mu(\overline{\mathbb D}(0,R))$ is a closed disc in $\mathbb C$. It contains $\mu(1)=0$ and $\mu(s)$, hence, being convex, also $\lambda\mu(s)$. Therefore $\lambda\star s\in\mu(K)=\overline{\mathbb D}(0,R)$.

(For $R=1$ this is the ``if'' part of \cite[Lemma 7.3]{RS}: in the plane of $\mu(t)=1+v_{\rm eff}$ the disc $|t|\le1$ is a disc with $0$ on its boundary, which is mapped into itself by multiplication with any $\lambda\in[0,1]$. If $t$ is the transmissivity of a 2-terminal graph $F$ and $\lambda=1+v$ with $-1\le v\le0$, then by Corollary 1.2(1),(3) $\lambda\star t$ is the transmissivity of $F$ in parallel with an antiferromagnetic edge of weight $v$.)

\begin{nameddef}{Definition 2.7}[target sets]
Let $\Delta$, $\rho$ and the radii be as in Definition 2.4, let $|\alpha|<\rho$, and let $a,b\in\{1,\dots,\Delta-1\}$. Put \begin{gather*}
\mathcal T^\circ_{a,b}:=\{1\}\cup\overline{\mathbb D}(0,R_{a,b}),\\
\mathcal T_{a,b}:=\big\{\lambda\star s:\ \lambda\in[0,1],\ |s|\le R_{a,b}\big\}\ \supseteq\ \mathcal T^\circ_{a,b}
\end{gather*} ($\lambda\star s$ is defined because $|\alpha|R_{a,b}<\rho\cdot\frac1\rho=1$; the inclusion uses $\lambda\in\{0,1\}$). By Lemma 2.6 and (2.2), every $t\in\mathcal T_{a,b}$ satisfies \[|t|\le\max(1,R_{a,b})\le\min\big(\sqrt{r_a/\rho},\ \sqrt{r_b/\rho}\big). \tag{2.3}\] (The definition of $\mathcal T^\circ_{a,b}$ and the bound (2.3) for its elements make sense for every $\alpha$; they are used in this generality in \S4.)

\end{nameddef}

## \texorpdfstring{The master induction; Theorems A, A$'$, B; sharpness
{The master induction; Theorems A, A', B; sharpness}}
From here to the end of Lemma 3.2 fix an integer $\Delta\ge3$, a number $\rho\in(0,\rho^\star_\Delta]$ and $q\in\mathbb C$ with $|q-1|>1/\rho$, i.e.~$|\alpha|<\rho<1$ (so $q\notin\{0,1\}$). Radii and target sets $\mathcal T_{a,b}$ are those of Definitions 2.4 and 2.7.

A **certified leaf** is a weighted 2-terminal graph $L$ of type $(a_L,b_L)\in\{1,\dots,\Delta-1\}^2$ with $Z_L(q)\ne0$ and $t_L(q)\in\mathcal T_{a_L,b_L}$. A single edge $e$ of weight $v$ is a certified leaf of type $(1,1)$ in each of the following cases:

- $-1\le v\le0$: then $q+v\ne0$ (because $|q-1|>1$ excludes $q\in[0,1]$), so $Z_e=q(q+v)\ne0$, and $\mu(t_e)=1+v=:\lambda\in[0,1]$ gives $t_e=\mu(\lambda)=\mu(\lambda\mu(0))=\lambda\star0\in\mathcal T_{1,1}$ (Corollary 1.2(1)); for a chromatic edge, $t_e=1$;

- $(\mathrm W_\rho)$, i.e.~$q+v\ne0$ and $|t(v)|\le\rho$: then $Z_e=q(q+v)\ne0$ and $t_e=t(v)=1\star t(v)$ with $|t(v)|\le\rho=R_{1,1}$. This holds in particular under (W), which reads $q+v\ne0$ and $|t(v)|\le|\alpha|$.

For a set $\mathcal L$ of certified leaves let $\mathcal E(\mathcal L)$ be the smallest class of 2-terminal graphs that contains $\mathcal L$ and contains $F_1\bowtie F_2$ and $F_1\parallel F_2$ whenever $F_1,F_2\in\mathcal E(\mathcal L)$ and the composite has type in $\{1,\dots,\Delta-1\}^2$.

\begin{namedthm}{Proposition 3.1}[master induction]
Every $F\in\mathcal E(\mathcal L)$ of type $(a,b)$ satisfies $Z_F(q)\ne0$ and $t_F(q)\in\mathcal T_{a,b}$. If moreover $t_L(q)\in\mathcal T^\circ_{a_L,b_L}$ for all $L\in\mathcal L$, then $t_F(q)\in\mathcal T^\circ_{a,b}$.

\end{namedthm}

**Proof.** 
Induction on the construction of $F$; leaves are certified by assumption. Write $t_i=t_{F_i}(q)$.

*Series.* Let $F=F_1\bowtie F_2$ with $F_1$ of type $(a,b')$ and $F_2$ of type $(a',b)$. By Corollary 1.2(2), $Z_F=Z_{F_1}Z_{F_2}/q\ne0$ and $|t_F|=|\alpha||t_1||t_2|\le\rho|t_1||t_2|\le R_{a,b}$, by (2.3) and Lemma 2.5(2). So $t_F\in\overline{\mathbb D}(0,R_{a,b})\subseteq\mathcal T^\circ_{a,b}$.

*Parallel.* Let $F=F_1\parallel F_2$ with $F_i$ of type $(a_i,b_i)$, so $a_1+a_2=a\le\Delta-1$ and $b_1+b_2=b\le\Delta-1$; write $R_i:=R_{a_i,b_i}$ and $t_i=\lambda_i\star s_i$ with $\lambda_i\in[0,1]$, $|s_i|\le R_i$. By Lemma 2.5(3), $\rho R_1R_2<1$ and $P_\rho(R_1,R_2)\le R_{a,b}$. Hence, by Lemma 2.1(1), $1-\alpha s_1s_2\ne0$, and \begin{gather*}
s:=\frac{s_1+s_2-(1+\alpha)s_1s_2}{1-\alpha s_1s_2}\\
\text{satisfies}\quad |s|\le P_\rho(R_1,R_2)\le R_{a,b}\quad\text{and}\quad\mu(s)=\mu(s_1)\mu(s_2);
\end{gather*} the last identity is the algebra in the proof of Corollary 1.2(3) (note $|\alpha s_i|<\rho\cdot\frac1\rho=1$). Since $\mu(t_i)=\lambda_i\mu(s_i)$, we get \[\mu(t_1)\mu(t_2)=\lambda\,\mu(s),\qquad\lambda:=\lambda_1\lambda_2\in[0,1] .\] By Lemma 2.6 (applicable because $|\alpha s|<\rho R_{a,b}\le1$), $\lambda\star s=\mu(\lambda\mu(s))$ is finite, i.e.~$\lambda\mu(s)\ne\mu(\infty)=1/\alpha$; so $1-\alpha\mu(t_1)\mu(t_2)\ne0$. By (2.3), $|\alpha t_i|<\rho\max(1,R_i)\le1$, so (1.6) applies and gives $1-\alpha t_1t_2\ne0$. Corollary 1.2(3) now yields $Z_F\ne0$ and $\mu(t_F)=\mu(t_1)\mu(t_2)=\lambda\mu(s)$, that is, $t_F=\lambda\star s\in\mathcal T_{a,b}$. If $t_1,t_2\in\mathcal T^\circ$, we may take $\lambda_i\in\{0,1\}$, so $\lambda\in\{0,1\}$ and $t_F\in\mathcal T^\circ_{a,b}$.

\begin{namedthm}{Lemma 3.2}[closing]
Let $F_1,F_2\in\mathcal E(\mathcal L)$ have types $(a_i,b_i)$ with $a_1+a_2\le\Delta$ and $b_1+b_2\le\Delta$. Then $Z_{F_1\parallel F_2}(q)\ne0$.

\end{namedthm}

**Proof.** 
By Proposition 3.1 and (2.3), $|t_i|\le M_i:=\max(1,R_{a_i,b_i})$. The product $\rho M_1M_2$ is one of $\rho$, $\rho R_{a_1,b_1}$, $\rho R_{a_2,b_2}$, $\rho R_{a_1,b_1}R_{a_2,b_2}$, each of which is $\le1$ by Lemma 2.5(1),(4). As $|\alpha|<\rho$, we get $|\alpha t_1t_2|\le|\alpha|M_1M_2<\rho M_1M_2\le1$, so $1-\alpha t_1t_2\ne0$ and $Z_{F_1\parallel F_2}=(1-\alpha t_1t_2)Z_{F_1}Z_{F_2}/q^2\ne0$ by Corollary 1.2(3).

**Proof (Proof of Theorem A).** 
We use the following classical fact.

**(SP)** \cite{Dirac,Duffin,Oxley}; in this form \cite[\S3.2, Theorem 3.3 and Corollary 3.4]{RS} *Let $B$ be a nonseparable loopless graph with at least two edges (that is, a 2-connected graph, or two vertices joined by at least two parallel edges) which has no $K_4$ minor, and let $e=st\in E(B)$. Then $(B-e,s,t)$ is a 2-terminal series--parallel graph, i.e.~it is obtained from single edges by series and parallel compositions.* (Duffin's theorem: a nonseparable loopless graph with at least two edges contains no subdivision of $K_4$ --- equivalently no $K_4$ minor, since $K_4$ is cubic --- if and only if it can be obtained from a pair of parallel edges by series and parallel extensions of edges, i.e.~if and only if it is series--parallel in the sense of \cite{RS}. By \cite[Corollary 3.4]{RS}, if $H$ has at least one edge and $H+st$ is nonseparable and series--parallel, then $(H,s,t)$ is 2-terminal series--parallel. Apply this to $H=B-e$.)

Fix $\Delta\ge3$ and $q$ with $|q-1|>1/\rho^\star_\Delta$, and put $\rho:=\rho^\star_\Delta$, so $|\alpha|<\rho$. Let $G$ be $K_4$-minor-free with $\Delta(G)\le\Delta$ and with weights satisfying (AF) or (W); by the two cases listed before Proposition 3.1, every edge of $G$ is a certified leaf of type $(1,1)$.

If two weighted graphs share exactly one vertex, the partition function of their union is the product of their partition functions divided by $q$ (in the defining sum, $k(A)=k(A_1)+k(A_2)-1$); and $Z$ is multiplicative over connected components. Since $q\ne0$, it therefore suffices to show $Z_B(q)\ne0$ for each block $B$ of $G$. If $B$ has at most one edge, $Z_B\in\{q,\ q(q+v_e)\}$, which is not $0$ ($q+v_e\ne0$ in both cases listed before Proposition 3.1).

Otherwise pick $e=st\in E(B)$ and let $H:=(B-e,s,t)$, a 2-terminal series--parallel graph by (SP), so that $B=H\parallel e$. Fix an expression of $H$ by series and parallel compositions of single edges.

*Claim: every subexpression $F$ of $H$ has type in $\{1,\dots,\Delta-1\*^2$.} All terminal degrees are $\ge1$, since a 2-terminal series--parallel graph is connected and has an edge. For $H$ itself, $\deg_H(s)=\deg_B(s)-1\le\Delta-1$, and likewise for $t$. Now descend the expression. If $F=F_1\parallel F_2$ has type $(a,b)$, then $F_i$ has type $(a_i,b_i)$ with $a_1+a_2=a$, $b_1+b_2=b$, so $a_i\le a-1$ and $b_i\le b-1$. If $F=F_1\bowtie F_2$ with cut vertex $m$, the outer terminals keep their degrees, and $\deg_{F_1}(m)+\deg_{F_2}(m)=\deg_F(m)=\deg_B(m)\le\Delta$ (an internal vertex of a subexpression is not a terminal of any larger subexpression; in particular $m\notin\{s,t\}$, so $e$ is not at $m$, and all edges of $B$ at $m$ lie in $F$); both summands are $\ge1$, hence $\le\Delta-1$. This proves the claim.

Therefore $H\in\mathcal E(\mathcal L)$, where $\mathcal L$ is the set of edges of $B$ (as certified leaves), and Lemma 3.2 with $F_1=H$, $F_2=e$ gives $Z_B(q)=Z_{H\parallel e}(q)\ne0$. This proves the zero-free region. The bounds on $1/\rho^\star_\Delta$, the asymptotics and the Tribonacci value are Lemma 2.3(2)--(4).

*Consequence 1.* $|q-1|\ge\Delta-1>1/\rho^\star_\Delta$ by Lemma 2.3(2); and $\operatorname{Re}q>\Delta$ implies $|q-1|\ge\operatorname{Re}(q-1)>\Delta-1$.

*Consequence 2.* A series--parallel graph is $K_4$-minor-free, and deleting parallel edges changes neither $\chi$ nor the validity of $\Delta(G)\le k$. For $k\ge3$ the roots satisfy $|z-1|\le1/\rho^\star_k<\frac{2(k-1)}{\ln k}<\frac{2k}{\ln k}$ by Lemma 2.3(5), and $1/\rho^\star_k<\frac{k-1}{W((k-1)/2)}=(1+o(1))k/\ln k$ by Lemma 2.3(3). For $k=2$ the blocks are $K_2$ and cycles, and $\chi_{C_n}(q)=(q-1)^n+(-1)^n(q-1)$ has all its roots in $|q-1|\le1<\frac{2(2-1)}{\ln2}$ (as $\ln 2<1<2$).

*Sharpness of the constant in Consequence 2.* The matching lower bound is \cite[Corollary 5.2]{BHSW}: for all large $k$, $K_{2,k}$ (series--parallel, maximum degree $k$) has chromatic roots
\[z=\frac k{\ln k-\ln\ln k}\Big[1\pm\frac{\pi i}{\ln k}+O\Big(\frac{\ln\ln k}{\ln^2k}\Big)\Big].\]
Since $\frac k{\ln k-\ln\ln k}\ge\frac k{\ln k}\big(1+\frac{\ln\ln k}{\ln k}\big)$ and the bracket has modulus at least $1-O\big(\frac{\ln\ln k}{\ln^2k}\big)$, these roots satisfy \[|z|-\frac k{\ln k}\ge\frac{k\ln\ln k}{2\ln^2k}>1,\qquad\text{hence}\qquad |z-1|>\frac k{\ln k},\] for all large $k$.

Thus $1$ is the optimal asymptotic leading constant, while the uniform bound of Conjecture 6.1 with $C=1$ is false; the uniform bound holds with $C=2$, as shown above.

\begin{namedthm}{Theorem A$'$}[the degree of a series vertex is never used]
Let $\Delta\ge3$ and $|q-1|>1/\rho^\star_\Delta$, and let $(H,s,t)$ be a weighted 2-terminal series--parallel graph, with all edges satisfying (AF) or $(\mathrm W_{\rho^\star_\Delta})$ (for instance (W)), which admits an expression all of whose subexpressions have both terminal degrees $\le\Delta-1$. Then $Z_H(q)\ne0$, and $Z_{H\parallel e}(q)\ne0$ for every edge $e$ satisfying (AF) or $(\mathrm W_{\rho^\star_\Delta})$; in particular, for chromatic weights, $\chi_H(q)\ne0$ and $\chi_{H+st}(q)\ne0$.

\end{namedthm}

**Proof.** 
Let $\rho:=\rho^\star_\Delta$ and let $\mathcal L$ consist of the edges of $H$ and of $e$; these are certified leaves of type $(1,1)$ by the two cases listed before Proposition 3.1. Then $H\in\mathcal E(\mathcal L)$; apply Proposition 3.1, and Lemma 3.2 with $F_1=H$, $F_2=e$.

By the Claim above and the factorisation of $Z_G$ over blocks, Theorem A$'$ contains Theorem A, and it is strictly more general: the hypothesis bounds the degree of a series cut vertex only *on each side*, so such a vertex may have degree up to $2\Delta-2$. Example: $H=K_{2,\Delta-1}\bowtie K_{2,\Delta-1}$ (terminals: the two outer hubs); $H+st$ has a vertex of degree $2\Delta-2$, yet all its chromatic roots lie in $|q-1|\le1/\rho^\star_\Delta$. The bound on *both* terminals of a parallel composition cannot be relaxed to a bound on one of them: the leaf-joined trees $G^r_1=K_2^{\parallel r}$, $G^r_{n+1}=(K_2\bowtie G^r_n)^{\parallel r}$ have one terminal of degree $r$, all series cut vertices of degree $r+1$, and chromatic roots accumulating at every point of the circle $|q-1|=r$ \cite[Theorem 3.11]{RS}, whereas $1/\rho^\star_{r+1}<r$.

**Proof (Proof of Theorem B).** 
Let $\rho\le\rho^\star_\Delta$ and $|q-1|>1/\rho$, so $|\alpha|<\rho$. Let $G\in\mathcal W_\Delta(\mathcal B)$ be as in the theorem. The members of $\mathcal B$ are certified leaves by hypothesis, and so are the edges of $G$ outside the bricks (the two cases listed before Proposition 3.1); let $\mathcal L$ consist of all of these.

As in the proof of Theorem A it suffices to show $Z_{G'}(q)\ne0$ for every block $G'$ of $G$. A block with at most one edge has $Z_{G'}\in\{q,\ q(q+v_e)\}$, where $e$ is a bridge of $G$, and $q+v_e\ne0$ in both cases listed before Proposition 3.1.

So let $G'$ have at least two edges; it is given by an expression in single edges and bricks with terminals $s,t$. If the expression is a single brick, $Z_{G'}(q)\ne0$ by hypothesis. Its root cannot be a series composition $F_1\bowtie F_2$, whose middle vertex would be a cut vertex of the block $G'$. So $G'=F_1\parallel F_2$, where $F_i$ has type $(a_i,b_i)$ with $a_1+a_2=\deg_{G'}(s)\le\Delta$ and $b_1+b_2\le\Delta$; all four numbers are $\ge1$ (every leaf, hence every subexpression, has terminal degrees $\ge1$), hence $\le\Delta-1$.

Exactly as in the Claim in the proof of Theorem A, every subexpression of $F_1$ and of $F_2$ has type in $\{1,\dots,\Delta-1\}^2$ (parallel children have smaller terminal degrees; at a series cut vertex $m$ the two sides have degrees $\ge1$ adding up to $\deg_{G'}(m)\le\Delta$). Hence $F_1,F_2\in\mathcal E(\mathcal L)$ and $Z_{G'}(q)=Z_{F_1\parallel F_2}(q)\ne0$ by Lemma 3.2.

*Addendum.* Let $|q-1|>1/\rho^\star_\Delta$, i.e.~$|\alpha|<\rho^\star_\Delta$, and let $G\in\mathcal W_\Delta(\mathcal B)$, where all bricks have type $(\Delta-1,\Delta-1)$ and satisfy $Z_B(q)\ne0$, $|t_B(q)|<|q-1|=1/|\alpha|$, and the edges of $G$ outside the bricks satisfy (AF) or (W). Only finitely many bricks $B_1,\dots,B_n$ occur in the expressions of the blocks of $G$. Choose $\rho$ with \begin{gather*}
|\alpha|<\rho\le\rho^\star_\Delta\\
\text{and}\quad \rho\,|t_{B_i}(q)|\le1\quad(i=1,\dots,n)
\end{gather*} (possible because $|\alpha|<\rho^\star_\Delta$ and $|\alpha|\,|t_{B_i}(q)|<1$). Then $|q-1|>1/\rho$ and $|t_{B_i}(q)|\le1/\rho=R_{\Delta-1,\Delta-1}(\rho)$ by Lemma 2.5(1), so $B_1,\dots,B_n$ are bricks in the sense of Theorem B for this $\rho$; and (W) implies $(\mathrm W_\rho)$. Theorem B, applied with this $\rho$ and with the set $\{B_1,\dots,B_n\}$, gives $Z_G(q)\ne0$.

**Proof (Proof of Corollary B1).** 
Let $|q-1|>\Delta-1$; then $|q-1|>1/\rho^\star_\Delta$ by Lemma 2.3(2). The brick $D:=K_{\Delta+1}-e$ has type $(\Delta-1,\Delta-1)$. Writing $(q)_j=q(q-1)\cdots(q-j+1)$: identifying the terminals of $D$ gives $K_\Delta$ (plus parallel edges), so $Z^{\rm same}_D=(q)_\Delta$, and $Z^{\rm dif}_D=\chi_{K_{\Delta+1}}=(q)_\Delta(q-\Delta)$. Hence \[Z_D=(q)_\Delta\,(q-\Delta+1),\qquad t_D=1-\frac q{q-\Delta+1}=-\frac{\Delta-1}{q-(\Delta-1)} .\] Every integer $j\in\{0,\dots,\Delta-1\}$ has $|j-1|\le\Delta-2<|q-1|$, so $Z_D(q)\ne0$; and $|q-(\Delta-1)|\ge|q-1|-(\Delta-2)>1$, so $|t_D|<\Delta-1<|q-1|$. The Addendum to Theorem B applies. Sharpness: $K_{\Delta+1}=D\parallel K_2$ has maximum degree $\Delta$ and $\chi_{K_{\Delta+1}}(\Delta)=0$ with $|\Delta-1|=\Delta-1$.

\begin{namedthm}{Proposition 3.3}[Theorem A is sharp for weighted graphs]
Let $\Delta\ge3$ and $\rho^\star_\Delta<\rho'<1$, and put $q:=1-1/\rho'$; thus $q<0$, $\alpha=\rho'$ and $|q-1|=1/\rho'$. Then there is a 2-terminal series--parallel graph $H$ (loopless, multiple edges allowed) with $\Delta(H)\le\Delta$, each of whose edges is chromatic or has one and the same weight $v>0$, where $v$ satisfies (W), such that $Z_H(q,\mathbf v)=0$.

\end{namedthm}

**Proof.** 
We use \S2 with $\rho:=\rho'$ and write $\Phi=\Phi_{\rho'}$, $P=P_{\rho'}$. By Lemma 2.1(2), $\Phi$ is a strictly increasing bijection $[0,\infty)\to[1,1/\rho')$.

*(a) Weak edges.* For $x\in[0,\rho']$ let $e_x$ be an edge of weight $v(x):=-\frac{q\rho'x}{1+\rho'x}=\frac{(1-\rho')x}{1+\rho'x}\ge0$ (note $-q\rho'=1-\rho'$). Then $q+v(x)=\frac q{1+\rho'x}\ne0$ and $\frac{v(x)}{q+v(x)}=-\rho'x$, so by Corollary 1.2(1) $Z_{e_x}(q)=q(q+v(x))\ne0$ and $\alpha t_{e_x}=-\rho'x$, i.e.~$t_{e_x}=-x$. Moreover $\big|\frac{v(x)}{q+v(x)}\big|=\rho'x\le\rho'^2=\frac1{|q-1|^2}$, so $e_x$ satisfies (W), and $v(x)>0$ for $x>0$. (At $\alpha=\rho'$ one has $\mu(-x)=\frac{1+x}{1+\rho'x}=\Phi(x)$: on the negative real $t$-axis the linearising coordinate of Lemma 2.1 *is* $\mu$, and the majorant of Lemma 2.1(1) is attained.)

*(b) Compositions on the negative axis.* Let $F_1,F_2$ be 2-terminal graphs with $Z_{F_i}(q)\ne0$ and $t_{F_i}(q)=-x_i$, $x_i\ge0$. By Corollary 1.2(3), $Z_{F_1\parallel F_2}=(1-\rho'x_1x_2)Z_{F_1}Z_{F_2}/q^2$, and if $\rho'x_1x_2<1$ then \begin{gather*}
t_{F_1\parallel F_2}=\frac{-x_1-x_2-(1+\rho')x_1x_2}{1-\rho'x_1x_2}=-P(x_1,x_2),\\
\Phi\big(P(x_1,x_2)\big)=\Phi(x_1)\Phi(x_2)
\end{gather*} (Lemma 2.1(3)). By the identity $\frac1{\rho'}-\Phi(x_1)\Phi(x_2)=\frac{(1-\rho')(1-\rho'x_1x_2)}{\rho'(1+\rho'x_1)(1+\rho'x_2)}$ in the proof of Lemma 2.1(3), $\rho'x_1x_2<1$, resp. $=1$, if and only if $\Phi(x_1)\Phi(x_2)<1/\rho'$, resp. $=1/\rho'$. Hence, by induction on $k$: if $Z_F(q)\ne0$, $t_F(q)=-y$ with $y\ge0$ and $\Phi(y)^k<1/\rho'$, then the parallel composition $F^{\parallel k}$ of $k$ copies of $F$ has $Z_{F^{\parallel k}}(q)\ne0$ and $t_{F^{\parallel k}}(q)=-\Phi^{-1}(\Phi(y)^k)$ (for the step $k-1\to k$ take $F_1=F^{\parallel(k-1)}$, $x_1=\Phi^{-1}(\Phi(y)^{k-1})$, $F_2=F$, $x_2=y$); and if $k\ge2$ and $\Phi(y)^{k-1}<1/\rho'=\Phi(y)^k$, then $Z_{F^{\parallel k}}(q)=0$ (same $F_1,F_2$, now with $\rho'x_1x_2=1$). Finally, by Corollary 1.2(2), $K_2\bowtie F\bowtie K_2$ has $Z\ne0$ and $t=\alpha^2t_F=-\rho'^2y$.

*(c) The cascade.* Let $D:=\{x\ge0:\Phi(x)^{\Delta-1}<1/\rho'\}=[0,x_{\max})$, where $x_{\max}:=\Phi^{-1}(\rho'^{-1/(\Delta-1)})\in(0,\infty)$, and \[h:D\to[0,\infty),\qquad h(x):=\rho'^2\,\Phi^{-1}\big(\Phi(x)^{\Delta-1}\big).\] $h$ is continuous and nondecreasing, $h(0)=0$, and $h(x)\to\infty$ as $x\uparrow x_{\max}$. Put $G_0(x):=e_x$ and $G_n(x):=K_2\bowtie G_{n-1}(x)^{\parallel(\Delta-1)}\bowtie K_2$. Each $G_n(x)$ is a 2-terminal series--parallel graph whose terminals have degree $1$ and whose other vertices have degree $\le\Delta$ (the two new middle vertices have degree $1+(\Delta-1)\cdot1$; all other degrees are inherited). By (a), (b) and induction on $n$ (with $y=h^{n-1}(x)\in D$ and $k=\Delta-1$): *if $x,h(x),\dots,h^{n-1*(x)\in D$, then $Z_{G_n(x)}(q)\ne0$ and $t_{G_n(x)}(q)=-h^n(x)$.}

*(d) $h(x)>x$ for every $x\in D$ with $x\ge\rho'$.* For $x\in D$, $h(x)>x$ if and only if $\Phi^{-1}(\Phi(x)^{\Delta-1})>x/\rho'^2$ if and only if $\Phi(x)^{\Delta-1}>\Phi(x/\rho'^2)$. Put $\ell(s):=\ln\Phi(e^s)>0$ ($s\in\mathbb R$), $c:=2\ln(1/\rho')>0$ and $s:=\ln x$; the inequality reads $(\Delta-1)\ell(s)>\ell(s+c)$. At $s_0:=\ln\rho'$ it reads $(\Delta-1)\ln X_{\rho'}>\ln Y_{\rho'}$, i.e.~$\psi_\Delta(\rho')>0$, which holds by Lemma 2.3(1) because $\rho^\star_\Delta<\rho'<1$. It therefore suffices that $s\mapsto\ln\ell(s+c)-\ln\ell(s)$ is nonincreasing, which holds if $\ln\ell$ is concave, i.e.~if $\ell\ell''\le\ell'^2$. With $r=e^s$, \begin{gather*}
\ell'=\frac{(1-\rho')r}{(1+r)(1+\rho'r)},\\
\ell''=\frac{(1-\rho')r\,(1-\rho'r^2)}{(1+r)^2(1+\rho'r)^2},
\end{gather*} so $\ell\ell''\le\ell'^2$ is equivalent to $\ell(s)(1-\rho'r^2)\le(1-\rho')r$. If $\rho'r^2\ge1$ the left side is $\le0$. Otherwise $\ln(1+u)\le u$ with $u=\Phi(r)-1=\frac{(1-\rho')r}{1+\rho'r}$ gives $\ell(s)(1-\rho'r^2)\le(1-\rho')r\,\frac{1-\rho'r^2}{1+\rho'r}\le(1-\rho')r$.

*(e) The zero.* Put $\xi_k:=h^k(\rho')$ as long as $\xi_0,\dots,\xi_{k-1}\in D$. By (d) and induction, $\rho'=\xi_0<\xi_1<\dots<\xi_k$ whenever $\xi_0,\dots,\xi_{k-1}\in D$.

Not all $\xi_k$ lie in $D$: otherwise they increase to a limit $\xi_\infty\le x_{\max}$; if $\xi_\infty<x_{\max}$, continuity gives $h(\xi_\infty)=\xi_\infty$ with $\xi_\infty\ge\rho'$, contradicting (d), and if $\xi_\infty=x_{\max}$, then $\xi_{k+1}=h(\xi_k)\to\infty$. Let $n\ge0$ be least with $\xi_n\notin D$, i.e.~$\Phi(\xi_n)^{\Delta-1}\ge1/\rho'$ ($n=0$ is possible), and let $j$ be least with $\Phi(\xi_n)^j\ge1/\rho'$; since $\Phi(\xi_n)<1/\rho'$, $2\le j\le\Delta-1$.

For $x\in[0,\rho']$ and $0\le k\le n$, $h^k(x)$ is defined and $0\le h^k(x)\le\xi_k$ (induction: for $k<n$, $h^k(x)\le\xi_k\in D$, $D$ is an interval containing $0$, and $h$ is nondecreasing). So $f(x):=\Phi(h^n(x))^j$ is continuous and nondecreasing on $[0,\rho']$, with $f(0)=1<1/\rho'\le f(\rho')$; choose $x'\in(0,\rho']$ with $f(x')=1/\rho'$, and put $G:=G_n(x')$, $\xi:=h^n(x')\le\xi_n$.

By (c), $Z_G(q)\ne0$ and $t_G(q)=-\xi$; and $\Phi(\xi)^{j-1}\le\Phi(\xi_n)^{j-1}<1/\rho'=\Phi(\xi)^j$ by the choice of $j$. By (b), $H:=G^{\parallel j}$ has $Z_H(q)=0$. $H$ is a 2-terminal series--parallel graph; its terminals have degree $j\le\Delta-1$ and its other vertices degree $\le\Delta$; its edges are chromatic or copies of $e_{x'}$, of weight $v(x')>0$ satisfying (W).

(Every $H$ produced is in the class of Theorem A, and $|q-1|=1/\rho'$ is arbitrarily close to $1/\rho^\star_\Delta$; this gives the multigraph statement of Proposition S. Below the threshold the same cascade is harmless: for $\rho'\le\rho^\star_\Delta$ one has $h(\rho')\le\rho'$ by Lemma 2.3(1), matching Theorem A. Note that in the weighted setting parallel copies of $e_x$ cannot simply be merged into one edge: by Corollary 1.2(1),(3), $k\ge2$ parallel copies of $e_x$ are equivalent to a single edge of transmissivity $-\Phi^{-1}(\Phi(x)^k)$, which exceeds $\rho'$ when $x$ is close to $\rho'$ and leaves (W). For $\Delta=3$, however, a two-phase construction avoids parallel edges altogether.)

\begin{namedthm}{Proposition 3.3$'$}[$\Delta=3$: weighted sharpness for simple graphs]
Let $\rho:=\rho^\star_3$ (so $\rho+\rho^2+\rho^3=1$ by Lemma 2.3(4)), let $\rho<\rho'<1$, and put $q:=1-1/\rho'$. Then there is a **simple** 2-terminal series--parallel graph $H$ with $\Delta(H)\le3$, each of whose edges is chromatic or has one and the same weight $v>0$ satisfying (W), such that $Z_H(q,\mathbf v)=0$.

\end{namedthm}

**Proof.** 
In Proposition 3.3 the weak edge $e_x$ joins the two terminals, so the bundle $e_x^{\parallel(\Delta-1)}$ inside $G_1(x)$ consists of parallel edges. To stay simple we double only gadgets without a direct terminal-to-terminal edge (Phase 2); the natural such gadget $S_0(x)=K_2\bowtie e_x\bowtie K_2$ has $|t_{S_0}|=\rho'^3$, which may lie below $\rho^\star_3$, and below $\rho^\star_3$ doubling need not increase $|t|$. Phase 1 therefore first pushes $|t|$ above $\rho^\star_3$ by adding one weak edge at a time in parallel to a gadget $S_n$ that has no direct terminal edge.

Keep the notation $\Phi=\Phi_{\rho'}$, $P=P_{\rho'}$ and $e_x$ ($x\in[0,\rho']$) from Proposition 3.3(a)--(b). From $\rho+\rho^2+\rho^3=1$ we have $\rho^2+\rho^3+\rho^4=\rho(\rho+\rho^2+\rho^3)=\rho$ and $\rho-1=-(\rho^2+\rho^3)=-\rho^2(1+\rho)$, whence \[\rho^2\big(\rho+y+(1+\rho)\rho y\big)-y(1-\rho^2y)=\rho^3+(\rho-1)y+\rho^2y^2=\rho^2(y-\rho)(y-1); \tag{3.1}\] setting $y=\rho$ in (3.1) and dividing by $\rho$ gives $\rho^3+\rho^3(1+\rho)+2\rho^2-1=0$.

*(a) Phase 1 (one weak edge per bundle).* For $x\in[0,\rho']$ put $S_0(x):=K_2\bowtie e_x\bowtie K_2$ and $S_{n+1}(x):=K_2\bowtie\big(e_x\parallel S_n(x)\big)\bowtie K_2$. By induction on $n$, every $S_n(x)$ is simple, has type $(1,1)$ and maximum degree $\le3$, and has **no direct edge joining its terminals** (its terminals have degree $1$, so $e_x\parallel S_n(x)$ adds $e_x$ between two non-adjacent vertices and has type $(2,2)$, and the two series edges restore type $(1,1)$ with middle vertices of degree $3$).

Define $\tilde h(y):=\rho'^2P_{\rho'}(\rho',y)$ for $y\in[0,\rho]$ (admissible since $\rho'^2y\le\rho'^2\rho<1$). Because $\sigma^2P_\sigma(r_1,y)=\sigma^2\big(r_1+y+(1+\sigma)r_1y\big)\sum_{k\ge0}(\sigma r_1y)^k$ is strictly increasing in $\sigma\in(0,1)$ and nondecreasing in $r_1\ge0$, (3.1) gives, for every $y\in[0,\rho]$, \[\tilde h(y)>\rho^2P_\rho(\rho,y)=y+\frac{\rho^2(y-\rho)(y-1)}{1-\rho^2y}\ge y.\]

Start with $y_0:=\rho'^3=-t_{S_0(\rho')}$ and set $y_{n+1}:=\tilde h(y_n)$ as long as $y_n\le\rho$. The sequence cannot remain in $[0,\rho]$, else it would increase strictly to a fixed point of $\tilde h$ in $(0,\rho]$, which does not exist. Let $N\ge0$ be least with $y_N>\rho$.

For every $x\in[0,\rho']$, induction on $n\le N$ via Proposition 3.3(b) gives $Z_{S_n(x)}(q)\ne0$ and $t_{S_n(x)}(q)=-y_n(x)$, where $y_n(x)$ is continuous and nondecreasing on $[0,\rho']$ with $0=y_n(0)\le y_n(x)\le y_n(\rho')=y_n$.

*(b) Phase 2 (the simple binary cascade).* For $x\in[0,\rho']$ put $G_0(x):=S_N(x)$ and $G_{m+1}(x):=K_2\bowtie\big(G_m(x)\parallel G_m(x)\big)\bowtie K_2$. By induction, every $G_m(x)$ is simple, has type $(1,1)$ and maximum degree $\le3$, and has no direct edge between its terminals (the parallel composition glues two graphs that have no direct terminal-to-terminal edge).

Let $D:=\{y\ge0:\Phi(y)^2<1/\rho'\}=[0,1/\sqrt{\rho'})$ and $h(y):=\rho'^2P_{\rho'}(y,y)$ on $D$. For $y\in D$ with $y>\rho$, \[h(y)-y=\frac{y\big(\rho'y^2+\rho'^2(1+\rho')y+2\rho'^2-1\big)}{1-\rho'y^2}>0,\] because the bracket is strictly increasing in $y>0$ and in $\rho'>0$ and vanishes at $(y,\rho')=(\rho,\rho)$.

Hence the iterates $\eta_m:=h^m(y_N)$ ($\eta_0=y_N>\rho$) increase strictly as long as they stay in $D$, and cannot all lie in $D$ (same limit check as in Proposition 3.3(e)). Let $M\ge0$ be least with $\eta_M\notin D$, i.e.~$\Phi(\eta_M)^2\ge1/\rho'$ (note $\eta_M\in(0,\infty)$ is well defined even when $M=0$, so $\Phi(\eta_M)<1/\rho'$ by Lemma 2.1(2)).

For $x\in[0,\rho']$, $f(x):=\Phi(h^M(y_N(x)))^2$ is continuous and nondecreasing on $[0,\rho']$ with $f(0)=1<1/\rho'\le f(\rho')$. Pick $x'\in(0,\rho']$ with $f(x')=1/\rho'$ and set $\eta:=h^M(y_N(x'))\le\eta_M$. Then $Z_{G_M(x')}(q)\ne0$, $t_{G_M(x')}(q)=-\eta$, and $\Phi(\eta)<1/\rho'=\Phi(\eta)^2$, so $H:=G_M(x')\parallel G_M(x')$ satisfies $Z_H(q)=0$ by Proposition 3.3(b). Since $G_M(x')$ is simple of type $(1,1)$ with no direct terminal-to-terminal edge, $H$ is simple, with terminal degrees $2$ and all other vertex degrees $\le3$.

\begin{namedrem}{Remark 3.4}[rings; $K_{2,k}$ is not extremal]
For a 2-terminal graph $C$ and $m\ge1$ let \[N_m(C):=(C\bowtie K_2)^{\bowtie m}+st,\] i.e.~$m$ copies of $C$ and $m+1$ chromatic edges arranged in a cycle, consecutive copies being separated by one edge, except for one gap with two edges. This is the ring of \cite[\S6]{RS} ($m$ copies of a 2-terminal graph and one $K_2$ in a cycle), applied to $C\bowtie K_2$ so as not to raise degrees. The remark is not used elsewhere; it settles the status of the suggestion (b) of \cite{BHSW} quoted in \S0.

\end{namedrem}

*(i)* If $q\notin\{0,1\}$ and $Z_C(q)\ne0$, then $\chi_{N_m(C)}(q)=0$ if and only if $g_C^m=1$, where $g_C:=\alpha^2t_C(q)$. Indeed $S:=(C\bowtie K_2)^{\bowtie m}$ is a series composition of $2m$ pieces, so $Z_S\ne0$ and $t_S=\alpha^{2m-1}t_C^m$ by Corollary 1.2(2), and $\chi_{N_m(C)}=\chi_{S+st}=\frac{q-1}q(1-\alpha t_S)Z_S$ by Corollary 1.2(4).

*(ii) Beads $K_{2,k-1*$.} Let $k\ge3$ and $C:=K_{2,k-1}$ with its two hubs as terminals; then $N_m(C)$ is series--parallel of maximum degree $k$. Write $d=q-1$, so $\alpha=-1/d$ and $\frac{q-2}{q-1}=1+\alpha$. Counting colourings, $Z_{K_{2,j}}=q(q-1)^j+q(q-1)(q-2)^j=-\frac q\alpha\,d^j\big((1+\alpha)^j-\alpha\big)$ and $Z^{\rm same}_{K_{2,j}}=q(q-1)^j$, so by (1.1) \begin{gather*}
t_{K_{2,j}}=\frac{(1+\alpha)^j-1}{(1+\alpha)^j-\alpha},\\
g(\alpha):=g_{K_{2,k-1}}=\alpha^2\,\frac{w-1}{w-\alpha},\quad w:=(1+\alpha)^{k-1}.
\end{gather*} The chromatic roots of $K_{2,k}$ other than $0,1$ are the zeros of $A_k(d):=(d-1)^k+d^{k-1}$, i.e.~the solutions of $(1+\alpha)^k=\alpha$. Let $d_0$ be a zero of $A_k$ of largest modulus. Then: *($\alpha$) $|d_0|>1$ and $d_0\notin\mathbb R$; ($\beta$) $|d_0|^2\ne k-1$.* For ($\alpha$): $A_k(d)>0$ for $d\ge1$, and $|d-1|^k=(1+|d|)^k>|d|^{k-1}$ for $d\le0$, so every real zero lies in $(0,1)$; the zeros have product $1$ and sum $k-1$; if all had modulus $\le1$, all would have modulus $1$, and then $|d-1|=1$ would force $d=e^{\pm i\pi/3}$ and a sum $k/2\ne k-1$. For ($\beta$): $A_k$ is monic and $A_k(d)-A_k(0)\in d\,\mathbb Z[d]$ with $A_k(0)=(-1)^k$, so every zero of $A_k$, in particular $d_0$ and $\bar d_0$, is a unit in the ring of algebraic integers; hence so is $|d_0|^2=d_0\bar d_0$, and a rational integer unit is $\pm1$, whereas $k-1\ge2$. In particular $\rho^{(2,k)}=|d_0|$.

*(iii)* Let $\alpha_0:=-1/d_0$, so $(1+\alpha_0)^k=\alpha_0$, $0<|\alpha_0|<1$, $\operatorname{Im}\alpha_0\ne0$, and $w_0:=(1+\alpha_0)^{k-1}=\frac{\alpha_0}{1+\alpha_0}\ne\alpha_0$; hence $Z_{K_{2,k-1}}\ne0$ near $q_0:=1+d_0$, and from $w_0-1=-\frac1{1+\alpha_0}$, $w_0-\alpha_0=-\frac{\alpha_0^2}{1+\alpha_0}$ we get $g(\alpha_0)=1$. Differentiating $\ln g=2\ln\alpha+\ln(w-1)-\ln(w-\alpha)$ with $\alpha w'=(k-1)\frac{\alpha w}{1+\alpha}$ and inserting these values, \[L:=\frac{\alpha_0g'(\alpha_0)}{g(\alpha_0)}=2-\frac{(k-1)\alpha_0^2}{1+\alpha_0}+\frac{k-1}{1+\alpha_0}-\frac{1+\alpha_0}{\alpha_0}=k-(k-1)\alpha_0-\frac1{\alpha_0},\] \begin{gather*}
\operatorname{Im}L=\operatorname{Im}\alpha_0\,\big(|\alpha_0|^{-2}-(k-1)\big)=\operatorname{Im}\alpha_0\,\big(|d_0|^2-(k-1)\big)\ne0\\
\text{by ($\alpha$), ($\beta$)}.
\end{gather*}

*(iv)* As $g'(\alpha_0)=L/\alpha_0\ne0$, the inverse function theorem gives a holomorphic $\varphi$ near $1$ with $g\circ\varphi=\mathrm{id}$ and $\varphi(1)=\alpha_0$. For real $\varepsilon$ near $0$ put $\alpha(\varepsilon):=\varphi(e^{i\varepsilon})$; then $\frac d{d\varepsilon}\ln\alpha(\varepsilon)\big|_0=\frac iL$, so \[|\alpha(\varepsilon)|=|\alpha_0|\Big(1+\varepsilon\,\frac{\operatorname{Im}L}{|L|^2}+O(\varepsilon^2)\Big).\] Take $\varepsilon=-\operatorname{sign}(\operatorname{Im}L)\,2\pi/m$ with $m$ large and $q:=1-1/\alpha(\varepsilon)$. Since $\alpha(\varepsilon)$ is close to $\alpha_0\notin\mathbb R$, we have $\alpha(\varepsilon)\notin\{0,1\}$, $q\notin\{0,1\}$, $Z_{K_{2,k-1}}(q)\ne0$, $g(\alpha(\varepsilon))^m=1$, and $|q-1|=1/|\alpha(\varepsilon)|>1/|\alpha_0|=\rho^{(2,k)}$; by (i), $q$ is a chromatic root of $N_m(K_{2,k-1})$. *So for every $k\ge3$ and every large $m$, the series--parallel graph $N_m(K_{2,k-1*)$ of maximum degree $k$ has a chromatic root with $|q-1|>\rho^{(2,k)}$}: the suggestion of \cite{BHSW} after Conjecture 6.1 that $K_{2,k}$ is the worst case among series--parallel graphs of maximum degree $k$ is false for every $k\ge3$.

(Numerical illustration, not used: for $k=3$ the bead $K_{2,2}$ is the $4$-cycle, $\rho^{(2,3)}=1.52470\ldots$, and already the $12$-vertex subcubic ring of three $4$-cycles joined cyclically by three single edges --- not of the form $N_m$, as no gap has two edges --- has a chromatic root with $|q-1|=1.53831\ldots$, while $N_{21}(K_{2,2})$ has one with $|q-1|=1.52485\ldots$)

## Proof of Theorem C (subcubic SPQR reduction)

In a 2-connected subcubic graph the degree bound is very restrictive: every R-node skeleton is cubic and every child of an R-node has type $(1,1)$ (Lemma 4.1). A pertinent graph of type $(1,1)$ is $K_2$ (with $t=1$), $K_2\bowtie K_2$ (with $t=\alpha_q$), or a doubly buffered chain $K_2\bowtie F'\bowtie K_2$ whose two outer edges multiply $t_{F'}$ by $\alpha_q^2$; when $|t_{F'}|<1/\rho$ this puts $t$ in $\mathbb D(0,|\alpha_q|^2/\rho)$, which explains the input set $I_\rho(q)$ of Theorem C. Raising $\rho$ from $|\alpha_q|$ (Version I) to $\frac12$ (Version II) shrinks this input disc, at the price of tightening the required output bound $1/\rho$ in (0.2) from $|q-1|$ to $2$.

**SPQR trees** \cite{DBT}; the underlying decomposition into 3-connected components is due to Tutte \cite{Tutte66} and Hopcroft--Tarjan \cite{HT}, see also \cite{GM}. Let $G$ be a 2-connected simple graph with at least three vertices and $e_0=s_0t_0\in E(G)$. The SPQR tree of $G$ rooted at $e_0$ (with one Q-node for every edge of $G$) has nodes of four kinds (S, P, Q, R); every non-root node $\mu$ has two *poles* $s_\mu,t_\mu$ and a *pertinent graph* $H_\mu\subseteq G-e_0$, a connected subgraph containing both poles and at least one edge, such that (writing $G[E']$ for the subgraph formed by the edges in $E'$ and their ends):

- **(T1)** $E(G)$ is the disjoint union of $E(H_\mu)$ and $E_{\rm ext}(\mu)\ni e_0$, and the subgraphs $H_\mu$ and $G[E_{\rm ext}(\mu)]$ have no common vertex other than $s_\mu,t_\mu$.

- **(T2)** If $\mu$ is a Q-node, $H_\mu$ is a single edge $s_\mu t_\mu$ of $G$. If $\mu$ is an S-node with children $\mu_1,\dots,\mu_k$ ($k\ge2$, in order), then $H_\mu=H_{\mu_1}\bowtie\dots\bowtie H_{\mu_k}$. If $\mu$ is a P-node with children $\mu_1,\dots,\mu_k$ ($k\ge2$), then $H_\mu=H_{\mu_1}\parallel\dots\parallel H_{\mu_k}$. If $\mu$ is an R-node, its skeleton $\mathrm{skel}(\mu)$ is a simple 3-connected graph containing the *reference edge* $e_\mu=s_\mu t_\mu$, the other skeleton edges $e$ correspond to the children $\mu_e$ of $\mu$, and $H_\mu=(\mathrm{skel}(\mu)-e_\mu)[(H_{\mu_e})_e]$.

- **(T3)** No child of an S-node is an S-node.

- **(T4)** The root is the Q-node of $e_0$; it has one child $\mu_0$, with poles $s_0,t_0$, and $G=H_{\mu_0}+s_0t_0$.

Forgetting the root and the Q-nodes gives the tree of Tutte's 3-connected components of $G$, which is unique; in particular the set of R-node skeletons does not depend on the choice of $e_0$ (and (T3) expresses the maximality of the polygons). The proof of Theorem C uses one rooting only, so this independence serves merely to make the definition of $\mathcal G_3(\mathcal C)$ unambiguous.

\begin{namedthm}{Lemma 4.1}[degree collapse]
Let $G$ be a 2-connected simple graph with $\Delta(G)\le3$ and at least three vertices, rooted at $e_0$. For every non-root node $\mu$:

- $H_\mu$ has type in $\{1,2\}^2$.

- If $\mu$ is a P-node, it has exactly two children, both of type $(1,1)$; so $H_\mu$ has type $(2,2)$.

- If $\mu$ is an R-node, then $\mathrm{skel}(\mu)$ is cubic, $H_\mu$ has type $(2,2)$, and every child of $\mu$ has type $(1,1)$.

- If $H_\mu$ has type $(1,1)$, then $\mu$ is a Q-node, or an S-node whose first and last children are Q-nodes.

\end{namedthm}

**Proof.** 

- $H_\mu$ is connected with an edge, so both poles have degree $\ge1$ in it. Also $G[E_{\rm ext}(\mu)]$ has an edge at $s_\mu$: if $s_\mu$ is an end of $e_0\in E_{\rm ext}(\mu)$ this is immediate; otherwise pick an end $w\ne t_\mu$ of $e_0$, so $w\notin V(H_\mu)$ by (T1), and observe that if $E_{\rm ext}(\mu)$ had no edge at $s_\mu$ then every path in $G$ from $s_\mu$ to $w$ would have to leave $H_\mu$ at $t_\mu$, making $t_\mu$ a cut vertex. The same holds at $t_\mu$. Hence $\deg_{H_\mu}\le3-1=2$ at each pole.

- Each of the $k\ge2$ children has an edge at $s_\mu$ and one at $t_\mu$, and $\deg_{H_\mu}\le2$ at the poles; so $k=2$ and both children have type $(1,1)$.

- Let $B=\mathrm{skel}(\mu)$ and $u\in V(B)$. $B$ is 3-connected and simple, so $\deg_B(u)\ge3$. The edges of $G$ at $u$ are distributed over the pertinent graphs $H_{\mu_e}$ of the skeleton edges $e\ne e_\mu$ at $u$, each of which contributes at least $1$ by (1), together with $E_{\rm ext}(\mu)$ if $u$ is a pole of $\mu$, which contributes at least $1$ by the proof of (1). These are $\deg_B(u)$ contributors, so $3\ge\deg_G(u)\ge\deg_B(u)\ge3$ with equality throughout: $B$ is cubic, every child has degree exactly $1$ at each of its poles, and $\deg_{H_\mu}=3-1=2$ at the poles of $\mu$.

- By (2) and (3), P- and R-nodes have type $(2,2)$, so $\mu$ is a Q- or an S-node. In the latter case the first child has degree $\deg_{H_\mu}(s_\mu)=1$ at $s_\mu$, so it is not a P- or R-node, and by (T3) not an S-node; hence it is a Q-node. Likewise for the last child.

**Proof (Proof of Theorem C).** 
Let $q,\rho$ be as in the theorem; we use the radii of \S2 with $\Delta=3$, where $r_1=\rho$, $r_2=1/\rho$ and \[R_{1,1}=\rho,\qquad R_{1,2}=R_{2,1}=1,\qquad R_{2,2}=\frac1\rho .\] As in the proof of Theorem A (blocks on at most two vertices being $K_1$ or $K_2$, with $\chi\in\{q,q(q-1)\}$ and $q\notin\{0,1\}$) it suffices to prove $\chi_G(q)\ne0$ for a 2-connected simple $G\in\mathcal G_3(\mathcal C)$ with at least three vertices. Root its SPQR tree at an edge $e_0$. Call a **chain** any $H_{\mu_i}\bowtie\dots\bowtie H_{\mu_j}$ ($i\le j$) of consecutive children of an S-node, and any single pertinent graph. Every chain has type in $\{1,2\}^2$: its degree at an end is the degree, at that pole, of the first or last pertinent graph of the chain, which lies in $\{1,2\}$ by Lemma 4.1(1).

**Claim.** For every chain $F$, of type $(a,b)$:

- $Z_F(q)\ne0$ and $t_F(q)\in\mathcal T^\circ_{a,b}$;

- $t_F(q)=1$ or $|t_F(q)|<1/\rho$;

- if $F=H_\mu$ has type $(1,1)$, then $t_F(q)\in I_\rho(q)$.

*Proof of the Claim.* By induction from the leaves of the tree upwards. Note that $I_\rho(q)\subseteq\{1\}\cup\overline{\mathbb D}(0,|\alpha|)\subseteq\mathcal T^\circ_{1,1}$, because $|\alpha|^2/\rho\le|\alpha|\le\rho$.

*Q-node.* $F=K_2$: $Z=q(q-1)\ne0$ and $t=1$.

*Chains of length $\ge2$ (in particular S-nodes).* Write $F=F_1\bowtie F_2$ with $F_1$ a shorter chain of type $(a,b')$ and $F_2$ a single child of type $(a',b)$. The cut vertex $m$ is internal to the S-node pertinent graph containing the chain, and $F_1,F_2$ are edge-disjoint subgraphs of $G$ meeting at $m$, so $b'+a'\le\deg_G(m)\le3$ and $(b',a')\ne(2,2)$. By induction and Corollary 1.2(2), $Z_F\ne0$ and $|t_F|=|\alpha||t_1||t_2|\le\rho|t_1||t_2|$, which is $\le R_{a,b}$ and $<1/\rho$ by (2.3) and Lemma 2.5(2). This gives (i) and (ii). For (iii): by Lemma 4.1(4), an S-node of type $(1,1)$ is $K_2\bowtie K_2$, with $t=\alpha$, or $K_2\bowtie F'\bowtie K_2$ with $F'$ a chain, with $t=\alpha^2t_{F'}$ and $|t_{F'}|<1/\rho$ by (ii) (recall $1<1/\rho$); so $|t|<|\alpha|^2/\rho$.

*P-node.* By Lemma 4.1(2), $H_\mu=F_1\parallel F_2$ with both $F_i$ of type $(1,1)$, so $t_i\in I_\rho(q)$ by (iii): $t_i=1$ or $|t_i|\le|\alpha|$. If $t_2=1$: $\alpha t_1\ne1$ (as $t_1=1$ or $|\alpha t_1|\le|\alpha|^2<1$), so $Z_{H_\mu}\ne0$ and $t_{H_\mu}=1$ by Corollary 1.2(3); symmetrically if $t_1=1$. Otherwise $|t_i|\le|\alpha|\le\rho$, and Lemma 2.1(1),(3) and Corollary 1.2(3) give $Z_{H_\mu}\ne0$ and \[|t_{H_\mu}|\le P_\rho(|\alpha|,|\alpha|)\le P_\rho(\rho,\rho)=\Phi_\rho^{-1}(X_\rho^2)\le\Phi_\rho^{-1}(Y_\rho)=\frac1\rho ,\] where $X_\rho^2\le Y_\rho$ is Lemma 2.3(1) for $\Delta=3$. The second inequality is strict if $|\alpha|<\rho$, and the last one is strict if $\rho<\rho^\star_3$; one of the two holds by hypothesis. So (i) and (ii) hold.

*R-node.* By Lemma 4.1(3), $H_\mu=(B-e_\mu)[(H_{\mu_e})_e]$ with $B=\mathrm{skel}(\mu)\in\mathcal C$ (definition of $\mathcal G_3(\mathcal C)$) and all children of type $(1,1)$; by induction $Z_{H_{\mu_e}}\ne0$ and $t_e:=t_{H_{\mu_e}}\in I_\rho(q)$. By Lemma 1.1 and hypothesis (0.2), $Z_{H_\mu}\ne0$ and $|t_{H_\mu}|=|\Sigma'_{B-e_\mu}/\Sigma_{B-e_\mu}|<1/\rho=R_{2,2}$. This proves the Claim.

*Closing.* By (T4) and Corollary 1.2(4), $\chi_G(q)=\frac{q-1}q(1-\alpha t)Z_{H_{\mu_0}}(q)$ with $t=t_{H_{\mu_0}}(q)$. If $t=1$ then $1-\alpha\ne0$; otherwise $|\alpha t|\le\rho|t|<1$ by (ii). So $\chi_G(q)\ne0$.

*Versions.* For Version I take $\rho=|\alpha_q|$: the condition on $(q,\rho)$ is $|\alpha_q|<\rho^\star_3$, and $I_\rho(q)=\{1,\alpha\}\cup\mathbb D(0,|\alpha|)$, $1/\rho=|q-1|$. For Version II take $\rho=\frac12$: $\frac12<\rho^\star_3$ by Lemma 2.3(2), the condition is $|\alpha_q|\le\frac12$, and $I_\rho(q)=\{1,\alpha\}\cup\mathbb D(0,2|\alpha|^2)$. The Potts reformulation is Corollary 1.2(5) (note $|\alpha t_e|<1$ for $t_e\in I_\rho(q)$).

## Proof of Theorem D (weighted Wheatstone bridge) and Corollary D1

Deleting or contracting the middle edge $e_5$ of the Wheatstone bridge leaves two series--parallel 2-terminal graphs, so Lemma 5.1 expresses both skeleton sums through series--parallel data, in the factored form (5.1) and in the monomial forms (5.2)--(5.3). The termwise triangle inequality on (5.2)--(5.3) gives exactly the bound $2$ when at least two of the $t_i$ lie in the small disc, but it gives $12$, $4$ and $\frac{34}9$ in the cases with at most one such $t_i$; these cases are therefore treated through the cancellations visible in (5.1).

Let $\mathsf W=K_4-e_0$ have terminals $s,t$, inner vertices $u,v$ and edges $e_1=su$, $e_2=sv$, $e_3=tu$, $e_4=tv$, $e_5=uv$. For any 2-terminal skeleton $(S,s,t)$ write $N_S:=-\Sigma'_S$, so that $t_S=N_S/\Sigma_S$ whenever $\Sigma_S\ne0$.

\begin{namedthm}{Lemma 5.1}[deletion--contraction for skeleton sums]
Let $(S,s,t)$ be a 2-terminal graph and let $e\in E(S)$ be a non-loop edge that does not join $s$ and $t$. Then for all $q\in\mathbb C$ and $\boldsymbol\tau\in\mathbb C^{E(S)}$, with $\boldsymbol\tau'=(\tau_f)_{f\ne e}$, \begin{gather*}
\Sigma_S(q;\boldsymbol\tau)=(1-\tau_e)\,\Sigma_{S-e}(q;\boldsymbol\tau')+\tau_e\,\Sigma_{S/e}(q;\boldsymbol\tau'),\\
N_S(q;\boldsymbol\tau)=(1-\tau_e)\,N_{S-e}(q;\boldsymbol\tau')+\tau_e\,N_{S/e}(q;\boldsymbol\tau'),
\end{gather*} where $S/e$ retains the images of $s$ and $t$ as its two distinct terminals.

\end{namedthm}

**Proof.** 
For any graph $H$ and any non-loop edge $e\in E(H)$, one has $\mathrm{Fl}_{H/e}(q)=\mathrm{Fl}_{H-e}(q)+\mathrm{Fl}_H(q)$: for every integer $q\ge2$, each nowhere-zero $\mathbb Z_q$-flow on $H/e$ lifts to a unique $\mathbb Z_q$-flow on $H$ (conservation at one end of $e$ determines the value $k_e\in\mathbb Z_q$, and conservation at the other end then follows from conservation at the contracted vertex in $H/e$); the lifts with $k_e=0$, resp. $k_e\ne0$, are the nowhere-zero flows of $H-e$, resp. $H$. Hence, for every $A\subseteq E(S)\setminus\{e\}$, writing $A/e$ for $(A\cup\{e\})/e$, \[\mathrm{Fl}_A+\tau_e\,\mathrm{Fl}_{A\cup\{e\}}=\mathrm{Fl}_A+\tau_e(\mathrm{Fl}_{A/e}-\mathrm{Fl}_A)=(1-\tau_e)\,\mathrm{Fl}_A+\tau_e\,\mathrm{Fl}_{A/e},\] because $e$ is not a loop in $(V(S),A\cup\{e\})$. Since $e$ does not join $s$ and $t$, $e$ is not a loop in $(V(S),A\cup\{e\})+st$ either, so the same identity holds with $+st$ throughout. Multiplying by $\prod_{f\in A}\tau_f$ and summing over $A\subseteq E(S)\setminus\{e\}$ gives both claims.

**Proof (Proof of Theorem D).** 
**The two skeleton sums.** Apply Lemma 5.1 to the middle edge $e_5=uv$, with $\tau_i=\alpha t_i$. Both minors $\mathsf W-e_5=(e_1\bowtie e_3)\parallel(e_2\bowtie e_4)$ and $\mathsf W/e_5=(e_1\parallel e_2)\bowtie(e_3\parallel e_4)$ are 4-edge series--parallel graphs. By Corollary 1.2(2),(3),(5), a single edge $e_i$ has $\Sigma=1$ and $N=t_i$, $\Sigma$ is multiplicative under $\bowtie$, $\Sigma_{F_1\parallel F_2}=(1-\alpha t_{F_1}t_{F_2})\Sigma_{F_1}\Sigma_{F_2}$, and $N_F=t_F\Sigma_F$. Consequently \begin{gather*}
\Sigma_{\mathsf W}=(1-\alpha t_5)\,D_0+\alpha t_5\,D_1,\\
N_{\mathsf W}=(1-\alpha t_5)\,N_0+\alpha t_5\,N_1, \tag{5.1}
\end{gather*} where \begin{gather*}
D_0:=1-\alpha^3t_1t_2t_3t_4,\\
N_0:=\alpha\big(t_1t_3+t_2t_4-\alpha(1+\alpha)t_1t_2t_3t_4\big),
\end{gather*} \begin{gather*}
D_1:=(1-\alpha t_1t_2)(1-\alpha t_3t_4),\\
N_1:=\alpha\big(t_1+t_2-(1+\alpha)t_1t_2\big)\big(t_3+t_4-(1+\alpha)t_3t_4\big).
\end{gather*} Expanding (5.1) --- note $-\alpha t_5+\alpha t_5=0$ in $\Sigma_{\mathsf W}$, and $(t_1+t_2)(t_3+t_4)-(t_1t_3+t_2t_4)=t_1t_4+t_2t_3$ in $N_{\mathsf W}$ --- also gives the monomial forms \[\Sigma_{\mathsf W}=1-\alpha^2(t_1t_2+t_3t_4)t_5-\alpha^3t_1t_2t_3t_4+\alpha^3(1+\alpha)\,t_1t_2t_3t_4t_5, \tag{5.2}\] \begin{multline}N_{\mathsf W}=\alpha(t_1t_3+t_2t_4)+\alpha^2(t_1t_4+t_2t_3)t_5\\-\alpha^2(1+\alpha)\Big(t_1t_2t_3t_4+t_5(t_1t_2t_3+t_1t_2t_4+t_1t_3t_4+t_2t_3t_4)\Big)\\+\alpha^2(1+\alpha)(1+2\alpha)\,t_1t_2t_3t_4t_5. \tag{5.3}\end{multline}

Let $\operatorname{Re}q>3$. Then $\operatorname{Re}(q-1)>2$, so $q$ is strictly nearer to $2$ and to $3$ than to $1$, giving \begin{gather*}
|\alpha|<\tfrac12,\\
|1+\alpha|=\frac{|q-2|}{|q-1|}<1,\\
|1+2\alpha|=\frac{|q-3|}{|q-1|}<1. \tag{5.4}
\end{gather*} The automorphisms $s\leftrightarrow t$ and $u\leftrightarrow v$ act on the indices as $(13)(24)$ and $(12)(34)$; they generate a group $D$ of order $4$ which is transitive on $\{1,2,3,4\}$, fixes $5$, and preserves (5.1)--(5.3). Let $k$ be the number of indices $i$ with $t_i\ne1$ (so $|t_i|\le\frac12$ for these).

**Case $k=0$.** Here $D_0=1-\alpha^3=(1-\alpha)(1+\alpha+\alpha^2)$, $D_1=(1-\alpha)^2$, $N_0=\alpha(1-\alpha)(2+\alpha)$ and $N_1=\alpha(1-\alpha)^2$. Thus (5.1) factors at once as $\Sigma_{\mathsf W}=(1-\alpha)^2(1+\alpha)^2\ne0$ and $N_{\mathsf W}=2\alpha(1-\alpha)^2(1+\alpha)$, so $t_{\mathsf W}=\frac{2\alpha}{1+\alpha}=-\frac2{q-2}$ and $|t_{\mathsf W}|<2$ because $|q-2|>1$.

**Case $k=1$, outer edge.** By $D$ we may assume $t_4=t$, $|t|\le\frac12$, and the other $t_i=1$. From (5.1) with $\alpha t_5=\alpha$, $D_0=1-\alpha^3t$, $D_1=(1-\alpha)(1-\alpha t)$, $N_0=\alpha(1+t-\alpha(1+\alpha)t)$ and $N_1=\alpha(1-\alpha)(1-\alpha t)$, which combine directly into \begin{gather*}
\Sigma_{\mathsf W}=(1-\alpha)(1+\alpha)(1-\alpha^2t),\\
N_{\mathsf W}=\alpha(1-\alpha)(1+\alpha)\big(1+(1-2\alpha)t\big).
\end{gather*} By (5.4), $|1-\alpha^2t|>\frac78$ and $|\alpha||1+(1-2\alpha)t|<\frac12(1+2\cdot\frac12)=1$. Hence $\Sigma_{\mathsf W}\ne0$ and $|t_{\mathsf W}|<\frac87<2$.

**Case $k=1$, middle edge.** Here $t_5=t$, $|t|\le\frac12$, and $t_1=\dots=t_4=1$. Using $D_0,D_1,N_0,N_1$ from Case $k=0$, (5.1) gives \begin{gather*}
\Sigma_{\mathsf W}=(1-\alpha)\big[(1+\alpha+\alpha^2)-\alpha^2(2+\alpha)t\big],\\
N_{\mathsf W}=(1-\alpha)\alpha\big[(2+\alpha)-\alpha(1+2\alpha)t\big].
\end{gather*} Put $p:=q-1$ (so $\operatorname{Re}p>2$, $x:=|p|>2$ and $\alpha=-1/p$), $M:=2p-1$ and $Q:=p^2-p+1$. Multiplying out by $p^2$, \begin{gather*}
\Sigma_{\mathsf W}=\frac{1-\alpha}{p^2}\Big(Q-\frac Mp\,t\Big),\\
N_{\mathsf W}=-\frac{1-\alpha}{p^2}\Big(M+\frac{p-2}p\,t\Big),\\
\text{with}\quad 2Q=pM-(p-2).
\end{gather*} Using $2Q=pM-(p-2)$ and $|t|\le\frac12$, we estimate \begin{gather*}
2\Big|Q-\frac Mp\,t\Big|=\Big|M\Big(p-\frac{2t}p\Big)-(p-2)\Big|\ge|M|\Big(x-\frac1x\Big)-|p-2|,\\
\Big|M+\frac{p-2}p\,t\Big|\le|M|+\frac{|p-2|}{2x}.
\end{gather*} Subtracting the second bound from the first gives $\frac1x\big[|M|(x^2-x-1)-|p-2|(x+\frac12)\big]$. Now $|M|\ge2x-1>x+\frac12>0$ (since $x>2$), and $|p-2|^2=x^2-4\operatorname{Re}p+4<x^2-4$ (since $\operatorname{Re}p>2$). Writing $x=2+d$ with $d>0$, we have $x^2-x-1=d^2+3d+1>0$ and \[(x^2-x-1)^2-(x^2-4)=(d^2+3d+1)^2-(d^2+4d)=d^4+6d^3+10d^2+2d+1>0,\] so $x^2-x-1>\sqrt{x^2-4}>|p-2|$. Multiplying $|M|>x+\frac12>0$ by $x^2-x-1>|p-2|\ge0$ yields $2|Q-\frac Mpt|>|M+\frac{p-2}pt|\ge0$. Since $(1-\alpha)/p^2\ne0$, it follows that $\Sigma_{\mathsf W}\ne0$ and $|t_{\mathsf W}|=|N_{\mathsf W}/\Sigma_{\mathsf W}|<2$.

**Case $k\ge2$.** Let $r_i:=|t_i|\in\{1\}\cup[0,\frac12]$. By (5.4) the coefficients of (5.2) and (5.3) have moduli $|\alpha|^2<\frac14$, $|\alpha|^3<\frac18$, $|\alpha^3(1+\alpha)|<\frac18$, resp. $|\alpha|<\frac12$, $|\alpha|^2<\frac14$, $|\alpha^2(1+\alpha)|<\frac14$, $|\alpha^2(1+\alpha)(1+2\alpha)|<\frac14$. So $|\Sigma_{\mathsf W}|\ge1-\mathcal Z(\mathbf r)$ and $|N_{\mathsf W}|\le\mathcal N(\mathbf r)$, where \[\mathcal Z(\mathbf r):=\tfrac14(r_1r_2+r_3r_4)r_5+\tfrac18r_1r_2r_3r_4+\tfrac18r_1r_2r_3r_4r_5,\] \begin{multline*}\mathcal N(\mathbf r):=\tfrac12(r_1r_3+r_2r_4)+\tfrac14(r_1r_4+r_2r_3)r_5\\+\tfrac14\Big(r_1r_2r_3r_4+r_5(r_1r_2r_3+r_1r_2r_4+r_1r_3r_4+r_2r_3r_4)\Big)+\tfrac14r_1r_2r_3r_4r_5,\end{multline*} and the second inequality is strict unless $\mathcal N(\mathbf r)=0$. Both polynomials have nonnegative coefficients, hence are nondecreasing in each $r_i$. As $k\ge2$, $\mathbf r\le\mathbf r^*$ coordinatewise for some $\mathbf r^*$ with two entries $\frac12$ and three entries $1$. Under $D$ the $10$ pairs of indices form four orbits: $\{i,5\}$ ($i\le4$); $\{1,2\},\{3,4\}$; $\{1,3\},\{2,4\}$; $\{1,4\},\{2,3\}$; and $\mathcal Z$, $\mathcal N$ are $D$-invariant, like (5.2) and (5.3). So it suffices to evaluate four vectors:

\begin{center}
\renewcommand{\arraystretch}{1.6}
\begin{tabular}{@{}lccc@{}}
\toprule
$\mathbf r^*$ (the two entries $\frac12$) & $\mathcal Z(\mathbf r^*)$ & $\mathcal N(\mathbf r^*)$ & $\mathcal N/(1-\mathcal Z)$ \\
\midrule
$r_4=r_5=\frac12$ & $\frac14\cdot\frac34+\frac1{16}+\frac1{32}=\frac9{32}$ & $\frac34+\frac3{16}+\frac7{16}+\frac1{16}=\frac{23}{16}$ & $2$ \\
$r_3=r_4=\frac12$ & $\frac14\cdot\frac54+\frac1{32}+\frac1{32}=\frac38$ & $\frac12+\frac14+\frac7{16}+\frac1{16}=\frac54$ & $2$ \\
$r_2=r_4=\frac12$ & $\frac14+\frac1{32}+\frac1{32}=\frac5{16}$ & $\frac58+\frac14+\frac7{16}+\frac1{16}=\frac{11}8$ & $2$ \\
$r_2=r_3=\frac12$ & $\frac14+\frac1{32}+\frac1{32}=\frac5{16}$ & $\frac12+\frac5{16}+\frac7{16}+\frac1{16}=\frac{21}{16}$ & $\frac{21}{11}$ \\
\bottomrule
\end{tabular}
\end{center}

Hence $|\Sigma_{\mathsf W}|\ge1-\mathcal Z(\mathbf r)\ge1-\mathcal Z(\mathbf r^*)\ge\frac58>0$. If $\mathcal N(\mathbf r)=0$ then $t_{\mathsf W}=0$; otherwise \[|t_{\mathsf W}|<\frac{\mathcal N(\mathbf r)}{1-\mathcal Z(\mathbf r)}\le\frac{\mathcal N(\mathbf r^*)}{1-\mathcal Z(\mathbf r^*)}\le2 .\] The four cases are exhaustive, which proves Theorem D.

**Proof (Proof of Corollary D1).** 
Let $\operatorname{Re}q>3$, so $|\alpha|<\frac12$. Apply Theorem C (Version II, $\rho=\frac12$) with $\mathcal C=\{K_4\}$: for every edge $e_0$, $K_4-e_0\cong\mathsf W$ with terminals the ends of $e_0$, and $I_{1/2}(q)=\{1,\alpha\}\cup\mathbb D(0,2|\alpha|^2)\subseteq\{1\}\cup\overline{\mathbb D}(0,\frac12)$, so (0.2) with $1/\rho=2$ is contained in Theorem D. For the description of the class: at an R-node $\mu$ the five children have type $(1,1)$ and the poles have degree $3$ in $G$ and $2$ in $H_\mu$ (Lemma 4.1(3) and its proof), so the rest of the block, $G[E_{\rm ext}(\mu)]$, has degree $1$ at both poles; and a block without R-nodes is series--parallel by (T2) and (T4).

## Proof of Theorem E (prisms and Möbius ladders) and Corollary E1

Theorem E concerns chromatic weights only, but its proof needs the skeleton sums $\Sigma_{B-e_0}$ and $\Sigma'_{B-e_0}$ of a ladder with one edge $e_0$ deleted. We obtain both at once by giving $e_0$ a variable parameter $\tau_0$, keeping all other edges chromatic: $\Sigma_B$ is then affine in $\tau_0$, with constant term $\Sigma_{B-e_0}$ and linear coefficient $\Sigma'_{B-e_0}$. We compute $\Sigma_B$ with general step weights by a transfer matrix on $\mathbb Z_q$-flows. The sum $a_j+b_j$ of the two rail values is conserved along the ladder, and the colour symmetry fixing $\{0,s\}$ splits the transfer operator into a $2\times2$ block, a $3\times3$ block and scalars. At chromatic steps, $1+(q-1)\alpha=0$ kills the last column of each block, which yields closed forms (Corollary 6.2). For $L\ge4$ the resulting terms decay like $|x_1|^{L-1},|x_2|^{L-1}$ on $\operatorname{Re}q\ge3$, and the estimates of \S6.4--\S6.5 close (they use $L-2\ge2$); for $L=3$ these estimates are too weak, and we compute the three bricks exactly in \S6.3.

**Setup.** For $L\ge2$ label the rungs of $B\in\{P_L,M_{2L}\}$ as $u_jv_j$, $j=0,\dots,L-1$; the top and bottom rails of step $j$ are $u_ju_{j+1}$ and $v_jv_{j+1}$ for $0\le j\le L-2$, together with the closing edges $u_{L-1}u_0,\ v_{L-1}v_0$ for $P_L$ (put $\varepsilon:=0$, $\sigma:=+1$) or $u_{L-1}v_0,\ v_{L-1}u_0$ for $M_{2L}$ (put $\varepsilon:=1$, $\sigma:=-1$; note $M_4=K_4$ and $M_6=K_{3,3}$). For $P_L$ the cyclic shift $j\mapsto j+1\pmod L$ and the swap $u_j\leftrightarrow v_j$ are automorphisms. For $M_{2L}$ the rails form the Hamilton cycle $u_0u_1\dots u_{L-1}v_0v_1\dots v_{L-1}u_0$ and the rungs join its antipodal pairs, so the one-step rotation of this cycle is an automorphism mapping rails to rails and rungs to rungs. Hence every rung of $B$ is equivalent under automorphisms to $e_{\rm rung}:=u_0v_0$ and every rail to $e_{\rm rail}:=u_0u_1$. Put \[\Lambda:=q^2-3q+3,\qquad c_{+1}:=q^2-3q+1,\qquad c_{-1}:=-1.\]

### Flow-sector trace identity and chromatic collapse

Let $\boldsymbol\tau\in\mathbb C^{E(B)}$ assign parameter $\gamma_j$ to rung $j$, $\alpha_j$ to the top rail of step $j$, and $\beta_j$ to the bottom rail of step $j$. Put $p_j:=\alpha_j\beta_j$, $s_j:=\frac{\alpha_j+\beta_j}2$, $d_j:=\frac{\beta_j-\alpha_j}2$, $J_3:=\operatorname{diag}(-1,1,1)$, and \[A^{(2)}_j:=\begin{pmatrix}1-\gamma_jp_j&\big(1+(q-1)\gamma_j\big)(1-p_j)\\ \gamma_jp_j&\big(1+(q-1)\gamma_j\big)p_j\end{pmatrix},\] \[A^{(3)}_j:=\begin{pmatrix}(1-\gamma_j)s_j&(1+\gamma_j)d_j&\big(1+(q-1)\gamma_j\big)d_j\\ (1-\gamma_j)d_j&(1+\gamma_j)s_j-2\gamma_jp_j&\big(1+(q-1)\gamma_j\big)(s_j-p_j)\\ 0&2\gamma_jp_j&\big(1+(q-1)\gamma_j\big)p_j\end{pmatrix}.\]

\begin{namedthm}{Lemma 6.1}[flow-sector trace identity]
For all $L\ge2$, all $q\in\mathbb C$ and all $\boldsymbol\tau\in\mathbb C^{E(B)}$, \[\Sigma_B(q;\boldsymbol\tau)=\operatorname{tr}\big(A^{(2)}_{L-1}\cdots A^{(2)}_0\big)+(q-1)\,\operatorname{tr}\big(J_3^\varepsilon A^{(3)}_{L-1}\cdots A^{(3)}_0\big)+c_\sigma\prod_{j=0}^{L-1}(1-\gamma_j)p_j.\]

\end{namedthm}

**Proof.** 
For fixed $\boldsymbol\tau$ both sides are polynomials in $q$, so it suffices to take an integer $q\ge3$. Since $\mathrm{Fl}_A(q)$ counts the $\mathbb Z_q$-flows of $B$ with support $A$, we have $\Sigma_B(q;\boldsymbol\tau)=\sum_{\mathbf k}\prod_{e:\,k_e\ne0}\tau_e$, summed over all $\mathbb Z_q$-flows $\mathbf k$ of $B$. Orient each rung $u_j\to v_j$ and each rail forward from step $j$ to step $j+1$. If $(a_j,b_j)\in\mathbb Z_q^2$ are the flow values on the top and bottom rails leaving rung $j$ and $r_j$ is the flow on rung $j$, conservation at $u_j$ and $v_j$ reads $a_{j-1}=a_j+r_j$ and $b_{j-1}+r_j=b_j$, where $(a_{-1},b_{-1}):=(a_{L-1},b_{L-1})$ for $P_L$ and $:=(b_{L-1},a_{L-1})$ for $M_{2L}$. Thus a $\mathbb Z_q$-flow is a closed sequence of rail states $(a_j,b_j)$ with $r_j=a_{j-1}-a_j$, and the total longitudinal flow $s:=a_j+b_j\in\mathbb Z_q$ is conserved around the ladder.

Fix a sector $s\in\mathbb Z_q$, parameterise its states by $a\in\mathbb Z_q$ (so $b=s-a$), and let $V_s:=\mathbb C^{\mathbb Z_q}$, with standard basis $(\delta_a)_{a\in\mathbb Z_q}$ and all-ones vector $\mathbf 1$. Step $j$ contributes the weight $\gamma_j^{[a_j\ne a_{j-1}]}\,\alpha_j^{[a_j\ne0]}\,\beta_j^{[s-a_j\ne0]}$, so \begin{gather*}
\Sigma_B(q;\boldsymbol\tau)=\sum_{s\in\mathbb Z_q}\operatorname{tr}_{V_s}\big(\Theta_sT_{L-1}\cdots T_0\big),\\
T_j:=D_jR_j,\quad R_j:=(1-\gamma_j)I+\gamma_j\mathbf 1\mathbf 1^{\!\top},\quad D_j:=\operatorname{diag}\big(\alpha_j^{[a\ne0]}\beta_j^{[s-a\ne0]}\big)_a,
\end{gather*} where $\Theta_s=I$ for $P_L$ and $\Theta_s$ is the involution $\delta_a\mapsto\delta_{s-a}$ for $M_{2L}$.

In $V_0$ put $e_0:=\delta_0$ and $W_0:=\{f\in V_0:f(0)=0,\ \sum_af(a)=0\}$; as $q\ge3$, $V_0=\operatorname{span}(e_0,\mathbf 1)\oplus W_0$. For $s\ne0$ put $v_-:=\delta_0-\delta_s$, $v_+:=\delta_0+\delta_s$ and $W_s:=\{f\in V_s:f(0)=f(s)=0,\ \sum_af(a)=0\}$; as $q\ge3$, $V_s=\operatorname{span}(v_-,v_+,\mathbf 1)\oplus W_s$. On $W_0$ and $W_s$, $\mathbf 1^{\top}f=0$ and the diagonal of $D_j$ equals $p_j$ on $\operatorname{supp}(f)$, so $W_0,W_s$ are $T_j$-invariant with $T_j|_W=(1-\gamma_j)p_jI$. Next, \begin{gather*}
R_je_0=(1-\gamma_j)e_0+\gamma_j\mathbf 1,\\
R_jv_-=(1-\gamma_j)v_-,\\
R_jv_+=(1-\gamma_j)v_++2\gamma_j\mathbf 1,\\
R_j\mathbf 1=\big(1+(q-1)\gamma_j\big)\mathbf 1.
\end{gather*} In $V_0$, $D_je_0=e_0$ and $D_j(\mathbf 1-e_0)=p_j(\mathbf 1-e_0)$, so $D_j\mathbf 1=(1-p_j)e_0+p_j\mathbf 1$; multiplying $D_jR_j$ in the basis $(e_0,\mathbf 1)$ gives $A^{(2)}_j$. In $V_s$ ($s\ne0$), $D_j\delta_0=\beta_j\delta_0=(s_j+d_j)\delta_0$ and $D_j\delta_s=\alpha_j\delta_s=(s_j-d_j)\delta_s$, so $D_jv_-=s_jv_-+d_jv_+$, $D_jv_+=d_jv_-+s_jv_+$, and $D_j\mathbf 1=D_jv_++p_j(\mathbf 1-v_+)=d_jv_-+(s_j-p_j)v_++p_j\mathbf 1$; multiplying $D_jR_j$ in the basis $(v_-,v_+,\mathbf 1)$ gives $A^{(3)}_j$, independent of $s\ne0$. Under $a\mapsto s-a$, $\Theta_0$ fixes $e_0$ and $\mathbf 1$ and preserves $W_0$, while for $s\ne0$ $\Theta_s$ acts on $(v_-,v_+,\mathbf 1)$ as $J_3$ and preserves $W_s$.

Finally we sum $\operatorname{tr}(\Theta_s^\varepsilon|_{W_s})$ over $s\in\mathbb Z_q$. For $P_L$ ($\varepsilon=0$) this is $\sum_s\dim W_s=(q-2)+(q-1)(q-3)=q^2-3q+1=c_{+1}$. For $M_{2L}$ ($\varepsilon=1$), $\Theta_s$ permutes $\mathbb Z_q\setminus\{0\}$ (for $s=0$) or $\mathbb Z_q\setminus\{0,s\}$ (for $s\ne0$), so on the zero-sum hyperplane $W_s$ its trace is $(\#\text{fixed points})-1$. If $q$ is odd, $a\mapsto-a$ has $0$ fixed points on $\mathbb Z_q\setminus\{0\}$ and $a\mapsto s-a$ has $1$ fixed point ($s/2\notin\{0,s\}$) for each $s\ne0$, giving $(0-1)+(q-1)(1-1)=-1$. If $q$ is even, $a=q/2$ is fixed in $V_0$ (trace $1-1=0$), the $\frac q2-1$ nonzero even sectors each have $2$ fixed points (trace $2-1=1$), and the $\frac q2$ odd sectors have $0$ fixed points (trace $0-1=-1$), again giving $0+(\frac q2-1)-\frac q2=-1=c_{-1}$.

\begin{namedthm}{Corollary 6.2}[chromatic collapse and single-edge deletion sums]
Let $L\ge3$, $B\in\{P_L,M_{2L}\}$ (all edges chromatic) and $q\in\mathbb C\setminus\{0,1\}$. Put $\mu_0:=1-\alpha^3=\frac{q\Lambda}{(q-1)^3}$, $x_1:=\frac{1-q}\Lambda$, $x_2:=\frac{3-q}\Lambda$ and $x_3:=\frac1\Lambda$. Then \[\chi_B(q)=\Lambda^L+(q-1)(3-q)^L+\sigma(q-1)(1-q)^L+c_\sigma; \tag{6.1}\] and whenever $\Lambda\ne0$ (so $\mu_0\ne0$), the skeleton sums of $(B-e,s,t)$ at $\boldsymbol\tau'=\alpha\mathbf 1$ are given by \[\frac{\Sigma_{B-e_{\rm rail}}}{\mu_0^{L-1}}=1-\frac{q-2}{2(q-1)}x_2^{L-1}-\sigma\frac q{2(q-1)}x_1^{L-1}, \tag{6.2}\] \[\frac{-\Sigma'_{B-e_{\rm rail}}}{\mu_0^{L-1}}=\frac1{(q-1)^2}-\frac{q^2-3q-2}{2(q-1)}x_2^{L-1}-\sigma\frac q2x_1^{L-1}+\frac{q\,c_\sigma}{(q-1)^2}x_3^{L-1}, \tag{6.3}\] \[\frac{\Sigma_{B-e_{\rm rung}}}{\mu_0^{L-1}}=\frac{1-\alpha^5}{1-\alpha^3}-x_1\,x_2^{L-2}(1+2\alpha+2\alpha^2)-\sigma\,x_1^{L-1}+c_\sigma\,\alpha^2\,x_3^{L-1}, \tag{6.4}\] \[\frac{-\Sigma'_{B-e_{\rm rung}}}{\mu_0^{L-1}}=\frac{\alpha^2(2-\alpha^2-\alpha^3)}{1-\alpha^3}+x_1\,x_2^{L-2}(1-2\alpha-4\alpha^2)-\sigma\,x_1^{L-1}+c_\sigma\,\alpha^2\,x_3^{L-1}. \tag{6.5}\]

\end{namedthm}

**Proof.** 
At a chromatic step ($\gamma_j=\alpha_j=\beta_j=\alpha$), we have $1+(q-1)\alpha=0$ (a chromatic rung annihilates constant flows) and $d_j=0$, $s_j=\alpha$, $p_j=\alpha^2$, so the last columns of $A^{(2)}$ and $A^{(3)}$ vanish: \begin{gather*}
A^{(2)}=\begin{pmatrix}\mu_0&0\\ \alpha^3&0\end{pmatrix},\\
A^{(3)}=\begin{pmatrix}\mu_-&0&0\\ 0&\mu_+&0\\ 0&2\alpha^3&0\end{pmatrix},\\
\big(A^{(2)}\big)^k=\mu_0^{k-1}A^{(2)},\\
\big(A^{(3)}\big)^k=\begin{pmatrix}\mu_-^k&0&0\\ 0&\mu_+^k&0\\ 0&2\alpha^3\mu_+^{k-1}&0\end{pmatrix}\quad(k\ge1),
\end{gather*} where $\mu_-:=\alpha(1-\alpha)$ and $\mu_+:=\alpha(1+\alpha)-2\alpha^3=\alpha(1-\alpha)(1+2\alpha)$; the scalar factor is $\mu_{\rm sc}:=\alpha^2(1-\alpha)$. Multiplying by $(q-1)^3$ gives $(q-1)^3\mu_0=q\Lambda$, $(q-1)^3\mu_-=q(1-q)$, $(q-1)^3\mu_+=q(3-q)$ and $(q-1)^3\mu_{\rm sc}=q$, so $\mu_-/\mu_0=x_1$, $\mu_+/\mu_0=x_2$ and $\mu_{\rm sc}/\mu_0=x_3$. Taking $k=L$ in Lemma 6.1 gives $\Sigma_B(q;\alpha\mathbf 1)=\mu_0^L+(q-1)(\mu_+^L+\sigma\mu_-^L)+c_\sigma\mu_{\rm sc}^L$, and multiplying by $q^{2L}(\frac{q-1}q)^{3L}$ (Corollary 1.2(5)) yields (6.1), a classical formula \cite{BDS}.

Now fix an edge $e_0=st\in\{e_{\rm rail},e_{\rm rung}\}$ in step $0$, give it a variable parameter $\tau_0$ and keep all other $\tau_e=\alpha$. Splitting the flow sum $\Sigma_B$ over $A\subseteq E(B)$ into $e_0\notin A$ and $e_0\in A$ (where $\mathrm{Fl}_A=\mathrm{Fl}_{(A\setminus\{e_0\})+st}$) gives \[\Sigma_B\big(q;\alpha\mathbf 1_{E\setminus\{e_0\}},\tau_0\big)=\Sigma_{B-e_0}(q;\alpha\mathbf 1)+\tau_0\,\Sigma'_{B-e_0}(q;\alpha\mathbf 1).\] We evaluate the left-hand side by Lemma 6.1 with $k=L-1\ge2$ chromatic steps $A_{L-1}\cdots A_1$ and step $0$:

- *Rail ($e_0=u_0u_1$):* $\gamma_0=\alpha$ (so $1+(q-1)\gamma_0=0$ and the last columns of $A^{(2)}_0,A^{(3)}_0$ still vanish), $\alpha_0=\tau_0$, $\beta_0=\alpha$, $p_0=\alpha\tau_0$, $s_0=\frac{\alpha+\tau_0}2$. Then $\operatorname{tr}((A^{(2)})^{L-1}A^{(2)}_0)=\mu_0^{L-1}(1-\alpha^2\tau_0)$, $\operatorname{tr}(J_3^\varepsilon(A^{(3)})^{L-1}A^{(3)}_0)=\sigma\mu_-^{L-1}\frac{1-\alpha}2(\alpha+\tau_0)+\mu_+^{L-1}\big(\frac{1+\alpha}2(\alpha+\tau_0)-2\alpha^2\tau_0\big)$, and the scalar term is $c_\sigma\mu_{\rm sc}^{L-1}(1-\alpha)\alpha\tau_0$. Dividing by $\mu_0^{L-1}$, using $(q-1)\alpha=-1$, $1+\alpha=\frac{q-2}{q-1}$, $1-\alpha=\frac q{q-1}$ and $(q-1)(1+\alpha-4\alpha^2)=\frac{q^2-3q-2}{q-1}$, and reading off the constant term and minus the coefficient of $\tau_0$ gives (6.2) and (6.3).

- *Rung ($e_0=u_0v_0$):* $\gamma_0=\tau_0$, $\alpha_0=\beta_0=\alpha$, so $d_0=0$, $s_0=\alpha$, $p_0=\alpha^2$. Using $(q-1)\alpha^3=-\alpha^2$, we find \begin{align*}\operatorname{tr}\big((A^{(2)})^{L-1}A^{(2)}_0\big)&=\mu_0^{L-2}\big[(1-\alpha^2\tau_0)\mu_0\\&\qquad+\big(1+(q-1)\tau_0\big)(1-\alpha^2)\alpha^3\big]\\&=\mu_0^{L-2}\big[(1-\alpha^5)-\alpha^2(2-\alpha^2-\alpha^3)\tau_0\big],\\\operatorname{tr}\big(J_3^\varepsilon(A^{(3)})^{L-1}A^{(3)}_0\big)&=\sigma\mu_-^{L-1}\alpha(1-\tau_0)\\&\quad+\mu_+^{L-2}\big[\mu_+\alpha\big(1+(1-2\alpha)\tau_0\big)\\&\qquad+2\alpha^3\big(1+(q-1)\tau_0\big)\alpha(1-\alpha)\big]\\&=\sigma\mu_-^{L-1}\alpha(1-\tau_0)\\&\quad+\mu_+^{L-2}\alpha^2(1-\alpha)\big[(1+2\alpha+2\alpha^2)+(1-2\alpha-4\alpha^2)\tau_0\big],\end{align*} while the scalar term is $c_\sigma\mu_{\rm sc}^{L-1}\alpha^2(1-\tau_0)$. Dividing by $\mu_0^{L-1}$ (noting $(q-1)\alpha=-1$ and $(q-1)\alpha^2(1-\alpha)/\mu_0=-\mu_-/\mu_0=-x_1$) and reading off the constant term and minus the coefficient of $\tau_0$ gives (6.4) and (6.5).

### \texorpdfstring{Tools on the half-plane $\overline{\mathbb H
:=\{\operatorname{Re}q\ge3\}$}{Tools on the half-plane Re q >= 3}}
We use the maximum modulus principle in the following form. **(MM)** *If $f=P/Q$ is rational with $Q\ne0$ on $\overline{\mathbb H*$ and $\deg P\le\deg Q$, then $f$ is holomorphic on the closed disc $\overline{\mathbb H}\cup\{\infty\}$ of the Riemann sphere, whose boundary is the line $\operatorname{Re}q=3$ together with $\infty$, so $\sup_{\overline{\mathbb H}}|f|=\sup_{y\in\mathbb R}|f(3+iy)|$; the same holds for $\sum_{j=1}^m|f_j|^2$ for finitely many such $f_j$, which is subharmonic.}

On the boundary line $q=3+iy$ put $\eta:=y^2\ge0$. Direct substitution gives \begin{gather*}|q|^2=\eta+9,\quad|q-1|^2=\eta+4,\quad|q-2|^2=\eta+1,\quad|q-3|^2=\eta,\\|\Lambda|^2=|(3-\eta)+3iy|^2=\eta^2+3\eta+9. \tag{6.6}\end{gather*}

\begin{namedthm}{Lemma 6.3}
For every $q\in\overline{\mathbb H}$:

- (E1) $|q-1|\ge2$, $\ |\frac q{q-1}|\le\frac32$, $\ |q-2|\le|q-1|$, $\ |q-3|\le|q-1|$, $\ |\alpha+\frac14|\le\frac14$;

- (E2) $\Lambda\ne0$, $\ |x_1|\le\frac23$, $\ |x_2|\le\frac13$, $\ |x_3|\le\frac13$;

- (E3) $\big|\frac{(q-1)^2}\Lambda\big|\le\frac53$;

- (E4) $|x_1|^2+|x_2|^2\le\frac7{15}$ and $|x_1|^2+\frac32|x_2|^2\le\frac12$.

\end{namedthm}

**Proof.** 
(E1) $\frac q{q-1}=1+\frac1{q-1}$ and $\alpha+\frac14=\frac{q-5}{4(q-1)}$; for $\operatorname{Re}q\ge3$ the point $q$ is at least as near to $2$, $3$ and $5$ as to $1$. (E2) The zeros of $\Lambda$ are $\frac{3\pm i\sqrt3}2\notin\overline{\mathbb H}$, so (MM) applies to $x_1,x_2,x_3$; on $q=3+iy$, by (6.6), $4|\Lambda|^2-9|q-1|^2=4\eta^2+3\eta\ge0$, $\ |\Lambda|^2-9|q-3|^2=(\eta-3)^2\ge0$ and $|\Lambda|^2-9=\eta^2+3\eta\ge0$. (E3) $(q-1)^2=\Lambda+(q-2)$, so $|\frac{(q-1)^2}\Lambda|\le1+|x_1|\le\frac53$. (E4) By (MM) and (6.6), on $q=3+iy$ we check $7(\eta^2+3\eta+9)-15(2\eta+4)=7\eta^2-9\eta+3>0$ (discriminant $81-84=-3<0$) and $(\eta^2+3\eta+9)-(5\eta+8)=(\eta-1)^2\ge0$.

### \texorpdfstring{Nonvanishing of rail deletions and the case $L=3$
{Nonvanishing of rail deletions and the case L=3}}
For **every** $L\ge3$ and $q\in\overline{\mathbb H}$, we have $\mu_0=\frac{q\Lambda}{(q-1)^3}\ne0$, and by (6.2), (E1) and (E2), \[\left|\frac{\Sigma_{B-e_{\rm rail}}}{\mu_0^{L-1}}\right|\ge1-\frac12\Big(\frac13\Big)^{L-1}-\frac34\Big(\frac23\Big)^{L-1}\ge1-\frac1{18}-\frac13=\frac{11}{18}>0,\] so $\chi_{B-e_{\rm rail}}(q)=q^{2L}(\frac{q-1}q)^{3L-1}\Sigma_{B-e_{\rm rail}}\ne0$ on $\overline{\mathbb H}$ by Corollary 1.2(5).

Specialise now to $L=3$. Here $M_6=K_{3,3}$ (bipartition $\{u_0,u_2,v_1\}\cup\{v_0,u_1,v_2\}$) is edge-transitive, so $K_{3,3}-e\cong M_6-e_{\rm rail}$; in particular $\chi_{K_{3,3}-e}(q)\ne0$ on $\overline{\mathbb H}$. By (6.1) at $L=3$ (using $\Lambda^3=q^6-9q^5+36q^4-81q^3+108q^2-81q+27$), \[\chi_{P_3}=q(q-1)(q-2)(q^3-6q^2+14q-13),\qquad \chi_{K_{3,3}}=q(q-1)(q^4-8q^3+28q^2-47q+31).\]

Direct colouring counts give $Z^{\rm same}_{B-e}$: in $K_{3,3}-e$, giving the terminals one colour $c$ ($q$ choices) leaves $C_4$ to be coloured from the remaining $q-1$ colours, so $Z^{\rm same}_{K_{3,3}-e}=q\,\chi_{C_4}(q-1)=q\big((q-2)^4+(q-2)\big)=q(q-1)(q-2)(q^2-5q+7)$; in $P_3-u_0v_0$, giving $u_0,v_0$ colour $c$ leaves $(q-1)(q-2)$ colourings of $u_1u_2$ and, by inclusion--exclusion, $(q-1)(q-2)-2(q-2)+1=q^2-5q+7$ compatible colourings of $v_1v_2$, giving the same polynomial; and in $P_3-u_0u_1$, colouring the triangle $v_0v_1v_2$ ($q(q-1)(q-2)$ ways) leaves $1\cdot(q-1)+(q-3)(q-2)=q^2-4q+5$ ways to assign a common colour to $u_0,u_1$ (avoiding $v_0,v_1$) and a colour to $u_2$.

Forming $Z_{B-e}=\chi_B+Z^{\rm same}_{B-e}$ and $t_{B-e}=1-qZ^{\rm same}_{B-e}/Z_{B-e}$:

- **$P_3-e_{\rm rung**$:} $Z=q(q-1)(q-2)^2\Lambda\ne0$ on $\overline{\mathbb H}$, and $t=\frac{2(q-3)}{(q-2)\Lambda}$. For $q\in\overline{\mathbb H}$, $|q-2|^2-|q-3|^2=2\operatorname{Re}q-5\ge1>0$ and $|\Lambda|\ge3$ (E2), so $|t|<\frac23<1$.

- **$P_3-e_{\rm rail**$:} $Z=q(q-1)(q-2)^2(q^2-3q+4)\ne0$ on $\overline{\mathbb H}$, and $t=-\frac{q^2-5q+8}{(q-2)(q^2-3q+4)}$. On $q=3+iy$ ($\eta=y^2$), $|q-2|\ge1$ and $|q^2-3q+4|^2-|q^2-5q+8|^2=|(4-\eta)+3iy|^2-|(2-\eta)+iy|^2=(\eta^2+\eta+16)-(\eta^2-3\eta+4)=4\eta+12>0$; since $t(3+iy)\to0$ as $|y|\to\infty$, (MM) gives $\sup_{\overline{\mathbb H}}|t|<1$.

- **$K_{3,3**-e$:} $Z=q(q-1)Q_4$ with $Q_4:=q^4-7q^3+21q^2-30q+17$, and $t=\frac{4q^2-16q+17}{Q_4}$. Because $Z=\chi_{K_{3,3}-e}\ne0$ on $\overline{\mathbb H}$, $Q_4$ has **no zeros in $\overline{\mathbb H**$}. On $q=3+iy$, $Q_4(3+iy)=(iy)^4+5(iy)^3+12(iy)^2+15(iy)+8=(\eta^2-12\eta+8)+iy(15-5\eta)$ and $4q^2-16q+17=(5-4\eta)+8iy$, so \begin{multline*}|Q_4|^2-|4q^2-16q+17|^2=(\eta^4+\eta^3+10\eta^2+33\eta+64)-(16\eta^2+24\eta+25)\\=(\eta^2-3)^2+\eta^3+9\eta+30>0.\end{multline*} Since $t(3+iy)\to0$ as $|y|\to\infty$, (MM) gives $\sup_{\overline{\mathbb H}}|t|<1$.

Thus $\chi_{B-e}(q)\ne0$ and $|t_{B-e}(q)|<1$ for $L=3$ and $q\in\overline{\mathbb H}$.

### \texorpdfstring{Rail deletion, $L\ge4$
{Rail deletion, L>=4}}
Let $L\ge4$ and $q\in\overline{\mathbb H}$. In (6.2), (E1) and (E2) give \[\left|\frac{\Sigma_{B-e_{\rm rail}}}{\mu_0^{L-1}}\right|\ge1-\frac12\Big(\frac13\Big)^3-\frac34\Big(\frac23\Big)^3=\frac{41}{54}>0.\] In (6.3) we bound the four terms using (E1)--(E3):

- $\big|\frac1{(q-1)^2}\big|\le\frac14$;

- $(q^2-3q-2)x_2=(\Lambda-5)\frac{3-q}\Lambda=(3-q)(1-5x_3)$, so $\big|\frac{q^2-3q-2}{2(q-1)}x_2^{L-1}\big|\le\frac12\cdot\frac{|q-3|}{|q-1|}\big(1+\frac53\big)|x_2|^{L-2}\le\frac43\cdot\frac19=\frac4{27}$;

- $qx_1^2=\frac q{q-1}\cdot\frac{(q-1)^2}\Lambda\cdot\frac{q-1}\Lambda$, so $|qx_1^2|\le\frac32\cdot\frac53\cdot\frac23=\frac53$ and $\big|\frac q2x_1^{L-1}\big|\le\frac56\cdot\frac23=\frac59$;

- $\big|\frac q{(q-1)^2}\big|\le\frac32\cdot\frac12=\frac34$; for $\sigma=+1$, $c_{+1}x_3=(\Lambda-2)x_3=1-2x_3$ has modulus $\le\frac53$, so $\big|\frac{q\,c_\sigma}{(q-1)^2}x_3^{L-1}\big|\le\frac34\cdot\frac53\cdot\frac19=\frac5{36}$; for $\sigma=-1$ it is $\le\frac34\cdot\frac1{27}<\frac5{36}$.

Hence $\big|\frac{\Sigma'_{B-e_{\rm rail}}}{\mu_0^{L-1}}\big|\le\frac14+\frac4{27}+\frac59+\frac5{36}=\frac{59}{54}$, so $\chi_{B-e_{\rm rail}}(q)\ne0$ and $|t_{B-e_{\rm rail}}(q)|\le\frac{59}{41}<\frac32$.

### \texorpdfstring{Rung deletion, $L\ge4$
{Rung deletion, L>=4}}
Let $L\ge4$ and $q\in\overline{\mathbb H}$, and write $p:=q-1$, so $\alpha=-1/p$ and $\Lambda=p^2-p+1$. Cancelling $1-\alpha$ in the first terms of (6.4) and (6.5) gives \begin{gather*}
\frac{1-\alpha^5}{1-\alpha^3}=1+\frac{\alpha^3(1+\alpha)}{1+\alpha+\alpha^2}=1-\frac{q-2}{(q-1)^2\Lambda},\\
\frac{\alpha^2(2-\alpha^2-\alpha^3)}{1-\alpha^3}=\frac{\alpha^2(2+2\alpha+\alpha^2)}{1+\alpha+\alpha^2}=\frac{2p^2-2p+1}{p^2\Lambda}=\frac{2\Lambda-1}{(q-1)^2\Lambda}.
\end{gather*} Both $\frac{q-2}{(q-1)^2\Lambda}$ and $\frac{2\Lambda-1}{(q-1)^2\Lambda}$ satisfy the hypotheses of (MM) (denominator zeros outside $\overline{\mathbb H}$, numerator degree $\le2<4$). On $q=3+iy$ ($\eta=y^2$), using (6.6) and $|2\Lambda-1|^2=|(5-2\eta)+6iy|^2=4\eta^2+16\eta+25$, \begin{multline*}|q-1|^4|\Lambda|^2-100|q-2|^2=(\eta+4)^2(\eta^2+3\eta+9)-100(\eta+1)\\=\eta^4+11\eta^3+49\eta^2+20\eta+44>0,\end{multline*} \begin{multline*}25|q-1|^4|\Lambda|^2-144|2\Lambda-1|^2=25(\eta+4)^2(\eta^2+3\eta+9)-144(4\eta^2+16\eta+25)\\=25\eta^4+275\eta^3+649\eta^2+696\eta\ge0,\end{multline*} so (MM) yields $\big|\frac{1-\alpha^5}{1-\alpha^3}\big|\ge1-\frac1{10}=\frac9{10}$ (strictly, as $\frac{q-2}{(q-1)^2\Lambda}\to0$ at $\infty$) and $\big|\frac{\alpha^2(2-\alpha^2-\alpha^3)}{1-\alpha^3}\big|\le\frac5{12}$ on $\overline{\mathbb H}$.

Next, put $u:=\alpha+\frac14$; by (E1), $|u|\le\frac14$. Substituting $\alpha=-\frac14+u$ gives \begin{gather*}
|1+2\alpha+2\alpha^2|=\big|\tfrac58+u+2u^2\big|\le\tfrac58+\tfrac14+\tfrac2{16}=1,\\
|1-2\alpha-4\alpha^2|=\big|\tfrac54-4u^2\big|\le\tfrac54+\tfrac4{16}=\tfrac32.
\end{gather*} Since $L-2\ge2$ and $|x_1|,|x_2|<1$ by (E2), combining these with (E4) gives \[|x_1|^{L-1}+|x_1||x_2|^{L-2}|1+2\alpha+2\alpha^2|\le|x_1|(|x_1|^2+|x_2|^2)\le\frac23\cdot\frac7{15}=\frac{14}{45},\] \[|x_1|^{L-1}+|x_1||x_2|^{L-2}|1-2\alpha-4\alpha^2|\le|x_1|\big(|x_1|^2+\tfrac32|x_2|^2\big)\le\frac23\cdot\frac12=\frac13.\] Finally, $|c_\sigma\alpha^2x_3^{L-1}|=|\alpha|^2|c_\sigma x_3||x_3|^{L-2}\le\frac14\cdot\frac53\cdot\frac19=\frac5{108}$ (recall $|c_{+1}x_3|=|1-2x_3|\le\frac53$ and $|c_{-1}x_3|\le\frac13$). Inserting these bounds into (6.4) and (6.5), \begin{gather*}
\left|\frac{\Sigma_{B-e_{\rm rung}}}{\mu_0^{L-1}}\right|>\frac9{10}-\frac{14}{45}-\frac5{108}=\frac{293}{540}>0,\\
\left|\frac{\Sigma'_{B-e_{\rm rung}}}{\mu_0^{L-1}}\right|\le\frac5{12}+\frac13+\frac5{108}=\frac{430}{540},
\end{gather*} so $\chi_{B-e_{\rm rung}}(q)\ne0$ and $|t_{B-e_{\rm rung}}(q)|<\frac{430}{293}<\frac32$.

### Conclusion

By \S6.3--\S6.5 and the Setup, $\chi_{B-e}(q)=Z_{B-e}(q)\ne0$ and $|t_{B-e}(q)|\le\max\big(1,\frac{59}{41},\frac{430}{293}\big)=\frac{430}{293}<\frac32$ (strict inequality throughout) for all $L\ge3$, all edges $e\in E(B)$ and all $q\in\overline{\mathbb H}$. Finally $|\alpha|=1/|q-1|\le\frac12$ by (E1), so $|\alpha t_{B-e}|<\frac12\cdot\frac32=\frac34<1$, and $\chi_B(q)=\frac{q-1}q(1-\alpha t_{B-e})Z_{B-e}(q)\ne0$ by Corollary 1.2(4).

\qed

**Proof (Proof of Corollary E1).** 
Let $\operatorname{Re}q>3$, so $|q-1|\ge\operatorname{Re}(q-1)>2>1/\rho^\star_3$ (Lemma 2.3(2)) and $|q-2|>1$. All edges are chromatic, hence satisfy (AF), and all bricks have type $(2,2)$ (their terminals are the ends of an edge deleted from a cubic graph). By the Addendum to Theorem B with $\Delta=3$ it suffices that every brick $F$ has $Z_F(q)\ne0$ and $|t_F(q)|<2$ $(<|q-1|)$. For $F=K_4-e$ the proof of Corollary B1 with $\Delta=3$ gives $Z_F=q(q-1)(q-2)^2\ne0$ and $|t_F|=\frac2{|q-2|}<2$. For $F=B-e$ with $B\in\{P_L,M_{2L}\}$, $L\ge3$, Theorem E gives $Z_F(q)=\chi_{B-e}(q)\ne0$ and $|t_F(q)|<\frac32<2$.

## AI assistance, verification, and acknowledgments

*Where AI contributed.* The language models Claude Fable 5.2, Claude Opus 5.5, Gemini 4 Carbon, and Gemini Helium did the heavy lifting throughout. They developed the informal proofs of all results in this note (Theorems A, A$'$ and B--E, Proposition S with Propositions 3.3 and 3.3$'$, Remark 3.4, Lemma 2.3 and the other lemmas, and all corollaries and consequences), wrote the Lean formalization described below, computed the decimal illustrations (which no proof uses), and drafted the prose of this note and of its overview. The author claims no mastery of the subject.

*What is checked in Lean.* A computer-checked Lean proof (standard axioms only; the statement `BHSWConj61.main\_target` is checked by Comparator) covers exactly the following: Lemma 2.3(1), the existence and uniqueness of $\rho^\star_\Delta$; Lemma 2.3(2), $1/\rho^\star_\Delta<\Delta-1$; the Lambert-$W$ inequality $1/\rho^\star_\Delta<(\Delta-1)/W((\Delta-1)/2)$, which is the first half of Lemma 2.3(3); the zero-free region $|q-1|>1/\rho^\star_\Delta$ of Theorem A for chromatic polynomials of finite simple $K_4$-minor-free graphs of maximum degree at most $\Delta$; and Consequence 1, $\chi_G(q)\ne0$ for $\operatorname{Re}q>\Delta$. It is archived at <https://doi.org/10.5281/zenodo.25552281>.

*What is not machine-checked.* The following are informal proofs only: the sharpness argument for the leading constant, namely the asymptotic evaluation $(\Delta-1)/W((\Delta-1)/2)=(1+o(1))\Delta/\ln\Delta$ in Lemma 2.3(3) and the matching lower bound from $K_{2,k}$ (quoted from \cite[Corollary 5.2]{BHSW}); Lemma 2.3(4)--(5) and Consequence 2, including the uniform bound with $C=2$; the weighted statements of Theorem A, Theorem A$'$, Proposition S, Theorem B, Remark 3.4, and Theorems C--E with their corollaries.

## References

- **[BHR]** F.~Bencs, J.~Huijben, and G.~Regts, *On the location of chromatic zeros of series-parallel graphs*, Electron. J. Combin. (2023), <https://doi.org/10.37236/11204>; [arXiv:2204.10038](https://arxiv.org/abs/2204.10038).

- **[BDS]** N.~L.~Biggs, R.~M.~Damerell, and D.~A.~Sands, *Recursive families of graphs*, J. Combin. Theory Ser. B **12** (1972), 123--131.

- **[BHSW]** J.~I.~Brown, C.~Hickman, A.~D.~Sokal, and D.~G.~Wagner, *On the chromatic roots of generalized theta graphs*, J. Combin. Theory Ser. B **83** (2001), 272--297; [arXiv:math/0012033](https://arxiv.org/abs/math/0012033).

- **[DBT]** G.~Di~Battista and R.~Tamassia, *On-line planarity testing*, SIAM J. Comput. **25** (1996), 956--997.

- **[Dirac]** G.~A.~Dirac, *A property of 4-chromatic graphs and some remarks on critical graphs*, J. London Math. Soc. **27** (1952), 85--92.

- **[Duffin]** R.~J.~Duffin, *Topology of series-parallel networks*, J. Math. Anal. Appl. **10** (1965), 303--318.

- **[GM]** C.~Gutwenger and P.~Mutzel, *A linear time implementation of SPQR-trees*, in: Graph Drawing (GD 2000), Lecture Notes in Comput. Sci. **1984**, Springer, 2001, 77--90.

- **[HT]** J.~E.~Hopcroft and R.~E.~Tarjan, *Dividing a graph into triconnected components*, SIAM J. Comput. **2** (1973), 135--158.

- **[Oxley]** J.~G.~Oxley, *Graphs and series-parallel networks*, in: Theory of Matroids (N.~White, ed.), Cambridge Univ. Press, 1986, 97--126.

- **[RS]** G.~F.~Royle and A.~D.~Sokal, *Linear bound in terms of maxmaxflow for the chromatic roots of series-parallel graphs*, SIAM J. Discrete Math. **29** (2015), 2117--2159; [arXiv:1307.1721](https://arxiv.org/abs/1307.1721). Item numbers refer to the arXiv version.

- **[Sokal]** A.~D.~Sokal, *The multivariate Tutte polynomial (alias Potts model) for graphs and matroids*, in: Surveys in Combinatorics 2005 (B.~S.~Webb, ed.), Cambridge Univ. Press, 2005, 173--226; [arXiv:math/0503607](https://arxiv.org/abs/math/0503607).

- **[Tutte54]** W.~T.~Tutte, *A contribution to the theory of chromatic polynomials*, Canad. J. Math. **6** (1954), 80--91.

- **[Tutte66]** W.~T.~Tutte, *Connectivity in Graphs*, Univ. of Toronto Press, 1966.

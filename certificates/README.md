# Checking finite plans against every unilateral behavior deviation

The programs use Python 3.10 or later with the standard library. From this directory run

```sh
python3 -m unittest -v
python3 examples.py
```

The first command includes a separate enumeration of all 32 possible pure responses per player on the reachable histories of a two-stage, three-player test. The other tests check a deliberately profitable deviation, invalid input, excessive probability of failure, the two honest target vectors and the cutoff calculations. The second command reproduces `results.txt`. All payoff calculations and all decisions about bounds use exact fractions. Decimal conversion is for display only.

## What is certified

There is a single live state with all live and terminal payoffs in $[0,1]$. Exactly one pure profile, all zeros, has absorption probability zero. For a pure action profile $a$ write $p(a)$ for its absorption probability and $R(a)$ for the conditional expected permanent reward vector on absorption. The reward taken on the move to an absorbing state is a live reward. Only the live rewards at the all-zero profile matter to the certificate beyond their bounds.

The input plan consists of $T$ stages of prescribed independent play, with a public finite memory. On survival after stage $T$, a deterministic rule assigns a player to punish, and all players use the specified stationary strategies for that assignment. Public memory can store the whole history if needed. The program assumes that the supplied play, memory update and assignment functions are deterministic functions of their arguments.

The output supplies a target $w$, an honest survival probability $d$, and a deviation estimate for each player. For tolerance $\varepsilon$, the cutoff method returns a sufficient integer $K$ or reports that the computed inequalities do not establish one. If it succeeds, for all $k\ge K$ and all players $i$,

$$
  |\gamma_k^i(\sigma)-w_i|\le\varepsilon,\qquad
  \sup_{\sigma_i'}\gamma_k^i(\sigma_i',\sigma_{-i})\le w_i+\varepsilon .
$$

The targets in the examples are those of the specific finite plans. Compactness in the existence proof supplies a common limiting target as the tolerances tend to zero.

## Why the bounds hold

First compute a punishment cap $J_i$ and a constant $L_i$ for each player. Under the fallback used for assignment to $i$, hold the rival mixtures fixed. If these rivals all play zero, put $J_i$ equal to the maximum of the live all-zero payoff and the conditional permanent rewards for unilateral nonzero actions of $i$. Put $L_i=1/\min_{a\ne 0}p(a)$. The total expected number of live stages with such a nonzero move is at most $L_i$, because each gives conditional absorption probability at least $1/L_i$ and the absorption events are disjoint. Other live stages have reward at most $J_i$. The expected reward on each terminal stage is bounded using the conditional reward at the earlier absorption.

Otherwise every action $b$ of $i$ has positive absorption probability $p_b$ against these rivals. Let $J_i$ be the maximum over $b$ of the corresponding conditional expected permanent rewards, averaging using the probabilities of the absorbing outcomes. Take $L_i=1/\min_b p_b$. All live stages together have expected length at most $L_i$, again by summing absorption probabilities. In either case, the expected total in any $k'$ remaining stages is at most $k'J_i+L_i$, uniformly in the behavior of $i$.

For the finite prefix give a correct assignment to $i$ credit $J_i$ for that deviator. Give a wrong assignment credit one. Termination by absorption has credit $R_i(a)$ in expectation. For honest play give terminal survival credit zero, and keep the same credit for absorption. Let $D_i(t,m)$ be the maximal deviation credit from stage $t$ and memory $m$. With zero-based stages and the prescribed law $x$ at $(t,m)$, write $m'(a)$ for the next memory on survival. The recursion used for $t<T$ is

$$
 D_i(t,m)=\max_b\sum_{a_{-i}} x_{-i}(a_{-i})
 \big[p(a)R_i(a)+(1-p(a))D_i(t+1,m'(a))\big],\qquad a=(b,a_{-i}).
$$

This holds at every history with memory $m$ by backwards induction. At the last stage only the current action can affect the credit. At earlier stages the displayed continuation term bounds the credit at each possible surviving history by the induction hypothesis. Randomizing over current actions cannot exceed the largest pure comparison. A maximizing pure action followed by maximizing responses attains the displayed credit. Thus conditioning on any extra history cannot improve it. A pure profile with two unsupported actions has zero probability under every unilateral deviation and may be omitted.

Write $D_i$ for the initial result. The ordinary expectation recursion under the prescribed products gives honest credit $w$ and survival probability $d$. For every $k\ge T$, comparison of the first $T$ stages with the credit and use of the fallback bound give

$$
 |\gamma_k^i(\sigma)-w_i|\le d+T/k,\qquad
 \sup_{\sigma_i'}\gamma_k^i(\sigma_i',\sigma_{-i})
             \le D_i+(T+L_i)/k .
$$

On a branch that absorbs within the plan, the permanent reward applies to every stage beyond $T$. On failure the honest remaining rewards are in $[0,1]$, and the deviating fallback reward is bounded as above. This proves the inequalities even if a deviator causes failure with probability one. Solving the two inequalities for $k$ gives the cutoff in the code.

## Two examples

Players here are numbered starting at zero. During the finite plan each stage designates the next player in cyclic order. All others continue. After a non-designated attempt on a surviving stage, prescribe all continuing and record the first such player. If play is still live after $T$ stages, assign that player or player zero in the absence of a flag. Every fallback prescribes all continuing. Live rewards are zero.

* The three-player game is the cyclic game of [Flesch, Thuijsman and Vrieze (1997)](https://doi.org/10.1007/BF01263273), with all rewards divided by three. Any attempt absorbs. The designated player attempts with probability $1/2$, for $T=24$ stages. The exact target is $(1-2^{-24})(1,2,1)/3$.
* In the five-player example any nonempty set of attempts absorbs with probability $1/2$. With $a_i=1$ for an attempt and $a_i=0$ for continuation, the permanent reward of player $i$ is $(2+(1-a_i)(2a_{i-1}-a_{i+1}))/4$ with cyclic indices. The designated player attempts with rational probability $4126/10000$ for $T=60$ stages. With $u=1-4126/20000$, the exact target of player $i$ is
$$
 (1-u^{60})\left(\frac12+
 \frac{1-u}{4(1-u^5)}
 (2u^{(i-1)\bmod 5}-u^{(i+1)\bmod 5})\right).
$$
Indeed within each cycle the first absorption at offset $j$ has weight $(1-u)u^j$ conditional on survival to that cycle. Summing the finite geometric series gives the formula.

For $\varepsilon=1/1000$ the certified sufficient cutoffs are 25,258 and 62,506 in the order above. Smaller cutoffs might work. The script checks the example profiles. The existence arguments in the two manuscripts are entirely mathematical and independent of these calculations.


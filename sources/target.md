# Speed limits for Schatten steepest descent on deep linear networks

## Summary

Train a product of L >= 2 matrices to equal a nonzero target matrix M by steepest descent on the square loss, each layer moving with speed at most one in its own Schatten p-norm (the p-norm of the singular values), with 1 < p_l <= infinity for every layer and all hidden widths at least the rank of M.
From tiny starts, the fastest conceivable time is attained exactly when the reciprocals 1/p_l sum to 1/2, or every p_l is infinite, or the target's nonzero singular values are all equal.
At sum 1/2, an open set of unaligned starts follows the straight path to the target.

"Tiny starts" are eps Wbar with eps -> 0. "Attained" means R = 1 for the speed ratio R below, so it concerns the best starts and not every start. "Unaligned" means that no relation between the singular vectors of the start and those of M is assumed; the condition on the start is the inequality J(Wbar) > theta_M of part 3 below.

## Setting

L >= 2 and h_0,...,h_L are positive integers. Weights are W = (W_1,...,W_L), W_l real of size
h_l x h_{l-1}, and P(W) = W_L W_{L-1}...W_1. The target M is a fixed nonzero real h_L x h_0 matrix of rank r
with nonzero singular values s_1 >= ... >= s_r > 0. All hidden widths h_1,...,h_{L-1} are at least r.

<A,B> = tr(A^T B); ||A||_F = <A,A>^{1/2}; ||A||_a = (sum_i sigma_i(A)^a)^{1/a} for 0 < a < infinity (a
quasi-norm if a < 1); ||A||_infinity is the largest singular value.

Layer l has an exponent p_l in (1,infinity]. Put 1/infinity = 0, S = 1/p_1 + ... + 1/p_L, and 1/S = infinity
if S = 0. Let A_l = W_L...W_{l+1}, B_l = W_{l-1}...W_1 (empty products are the identity) and
G_l = A_l^T (M - P(W)) B_l^T.

**Flow.** A solution is an absolutely continuous curve W on [0,infinity) such that, for almost every t and
every l, dW_l/dt is a maximiser of <G_l,X> over {X : ||X||_{p_l} <= 1}. (If G_l = 0, every X in the ball is a
maximiser.) Solutions exist for every start and need not be unique.

**Starts.** A start is a tuple Wbar with ||Wbar_l||_{p_l} <= 1 for all l. For eps > 0, W^eps is any solution
with W^eps(0) = eps Wbar, and P^eps(t) = P(W^eps(t)).

**Speed ratio.** For 0 < delta < 1, tau(eps,delta) is the infimum, over all starts and all solutions W^eps, of
the first time at which ||M - P^eps(t)||_F <= delta ||M||_F. Put T_* = ||M||_{1/S}^{1/L} and
R = lim_{delta->0} liminf_{eps->0} tau(eps,delta)/T_*. Widths, exponents and M are fixed in these limits.

**Alignment functional.** If all W_l are nonzero, J(W) = <M,P(W)> / prod_l ||W_l||_{p_l}.
Put theta_M = (||M||_F^2 - s_r^2)^{1/2}.

## Theorem

1. For all exponents p_1,...,p_L in (1,infinity], R >= 1.

2. R = 1 if and only if at least one of the following holds: S = 1/2; all nonzero singular values of M are
   equal; S = 0 (every p_l = infinity). In every other case R > 1.

3. Let S = 1/2. For every start Wbar with J(Wbar) > theta_M and every choice of solutions W^eps,
   sup_{t>=0} ||P^eps(t) - min(1, t^L/||M||_F) M||_F -> 0 as eps -> 0.
   The set of these starts is nonempty and contains a nonempty open set of tuples.

4. (Uniformity.) Let S = 1/2 and eta > 0. The convergence in 3 is uniform over all starts with
   J(Wbar) >= theta_M + eta and all solutions from them:
   sup over such Wbar and W^eps of sup_{t>=0} ||P^eps(t) - min(1, t^L/||M||_F) M||_F tends to 0 as eps -> 0.
   Suprema of errors are taken in [0,infinity], so the supremum over an empty family is 0.
   No lower bound on the layer norms ||Wbar_l||_{p_l} > 0, or on their ratios, is assumed.

5. (The threshold is optimal.) Let S = 1/2 and r >= 2. There is a start Wbar with J(Wbar) = theta_M exactly
   and, for each eps in (0, theta_M^{1/L}), a solution W^eps with ||P^eps(t) - M||_F >= s_r for all t >= 0.
   Hence ">" in 3 cannot be replaced by ">=".

## Explicit data for part 5

Let M = sum_{i<=r} s_i u_i v_i^T be a singular value decomposition. Choose orthonormal vectors
f^l_1,...,f^l_r in R^{h_l} for 0 <= l <= L with f^0_i = v_i and f^L_i = u_i. Put
Wbar_l = sum_{i<=r-1} (s_i/theta_M)^{2/p_l} f^l_i (f^{l-1}_i)^T.
The solution is W^eps_l(t) = min(eps + t, theta_M^{1/L}) Wbar_l. Its product tends to
sum_{i<=r-1} s_i u_i v_i^T and never contains the mode u_r v_r^T.

# Proof

Notation is that of `target.md`. For p in (1,infinity], p* is the conjugate exponent (p* = 1 if p = infinity) and
||.||_{p*} is the dual norm. Write m = ||M||_F, n_l = ||W_l||_{p_l}, Q = prod_l n_l, a = <M,P(W)>, so J = a/Q
when Q > 0. Along a solution ||dW_l/dt||_{p_l} <= 1, so

(0.1) n_l is 1-Lipschitz, and n_l(t) <= n_l(0) + t.

For a constant c >= 0 let (I_c) be the inclusion with G_l replaced by A_l^T (M - cP) B_l^T. The flow is (I_1).

## 1. Preliminary lemmas

**Lemma 1 (maximisers).** Let G != 0 have singular value decomposition G = sum_{i<=k} g_i y_i z_i^T, g_i > 0.
(a) If 1 < p < infinity, the maximiser of <G,X> over ||X||_p <= 1 is unique:
X = sum_i x_i y_i z_i^T with x_i = (g_i/||G||_{p*})^{p*-1} = (g_i/||G||_{p*})^{1/(p-1)}.
(b) If p = infinity, X is a maximiser iff ||X||_infinity <= 1 and X z_i = y_i for all i; then also X^T y_i = z_i.

*Proof.* (a) The displayed X has norm 1 and attains ||G||_{p*}; the Schatten p-norm is strictly convex, so the
maximiser is unique. (b) <G,X> = sum g_i <y_i,Xz_i> <= sum g_i, with equality iff Xz_i = y_i for all i. If
||X||_infinity <= 1 and Xz = y with unit vectors z, y, then <X^T y,z> = 1 and |X^T y| <= 1, so X^T y = z. QED

**Lemma 2 (compactness).** Let W^n solve (I_{c_n}) on [0,T'], with c_n -> c and W^n(0) bounded. A subsequence
converges uniformly on [0,T'] to a solution of (I_c).

*Proof.* The curves are equi-Lipschitz and bounded. By Arzela-Ascoli a subsequence converges uniformly to a
Lipschitz curve W, and the derivatives converge weakly* in L^infinity. The unit balls are closed and convex, so
||dW_l/dt||_{p_l} <= 1 a.e. The matrices G^n_l converge uniformly to G_l. On any interval E,
int_E <G^n_l, dW^n_l/dt> = int_E ||G^n_l||_{p_l*}; passing to the limit (strong times weak*),
int_E <G_l, dW_l/dt> = int_E ||G_l||_{p_l*}. The left integrand is at most the right one a.e., so they are equal
a.e. QED

By a diagonal argument the same holds on [0,infinity) with locally uniform convergence.

**Lemma 2a (existence).** For every c >= 0 and every tuple W^0, the inclusion (I_c) has a solution on [0,infinity)
with W(0) = W^0. In particular the flow has a solution from every start.

*Proof.* Write G_l(W) = A_l^T (M - cP(W)) B_l^T; it is a polynomial in the entries of W. For n >= 1 put t_k = k/n and
define a continuous curve W^n with W^n(0) = W^0 step by step: on [t_k,t_{k+1}] the layer W^n_l is affine, and its constant
velocity is a maximiser of <G_l(W^n(t_k)),X> over ||X||_{p_l} <= 1. A maximiser exists because the ball is compact. So W^n
is defined on [0,infinity), ||dW^n_l/dt||_{p_l} <= 1 except at the times t_k, and ||W^n_l(t)||_{p_l} <= ||W^0_l||_{p_l} + t.
For t in [t_k,t_{k+1}) let H^n_l(t) = G_l(W^n(t_k)) be the frozen gradient. By the choice of the velocity,

(1.0) <H^n_l, dW^n_l/dt> = ||H^n_l||_{p_l*} for almost every t.

Fix T' > 0. On [0,T'] all curves W^n stay in one compact set and are equi-Lipschitz, so, as in the proof of Lemma 2, a
subsequence converges uniformly to a Lipschitz curve W with W(0) = W^0, the derivatives converge weakly* to dW/dt, and
||dW_l/dt||_{p_l} <= 1 a.e. Every layer moves by at most 1/n in p_l-norm within a step, and G_l is uniformly continuous on
the compact set, so H^n_l - G_l(W^n) -> 0 and hence H^n_l -> G_l(W), uniformly on [0,T']. Integrate (1.0) over an interval E
and pass to the limit (strong times weak*): int_E <G_l(W), dW_l/dt> = int_E ||G_l(W)||_{p_l*}. The left integrand is at most
the right one a.e., so they are equal a.e., and W solves (I_c) on [0,T']. A diagonal argument over T' = 1,2,... gives one
curve that is a solution on [0,infinity). QED

**Lemma 3 (product inequality and its equality case).** Let S > 0, q = 1/S. Then ||P(W)||_q <= prod_l ||W_l||_{p_l}.
Suppose equality holds with P(W) != 0 of rank r. Put theta_i = (sigma_i(P)/||P||_q)^q for i <= r, so
sum theta_i = 1. Fix a singular value decomposition P = sum_{i<=r} sigma_i(P) u_i v_i^T. Then there are
orthonormal f^l_1,...,f^l_r in R^{h_l}, 0 <= l <= L, with f^0_i = v_i, f^L_i = u_i, such that for all l and i <= r

(1.1) W_l f^{l-1}_i = n_l theta_i^{1/p_l} f^l_i,  W_l^T f^l_i = n_l theta_i^{1/p_l} f^{l-1}_i,

and if p_l < infinity, W_l = n_l sum_{i<=r} theta_i^{1/p_l} f^l_i (f^{l-1}_i)^T.

*Proof.* If P = 0 the inequality is trivial. Let r = rank P, x_i = log sigma_i(P), and
y_i = sum_l log sigma_i(W_l) for i <= r; these are finite, since rank W_l >= r. Horn's inequality gives
sum_{i<=k} x_i <= sum_{i<=k} y_i for k <= r. Let phi(x) = e^{qx}, which is strictly convex and increasing. Then

phi(y_i) - phi(x_i) >= phi'(x_i)(y_i - x_i), strictly unless y_i = x_i.

As phi'(x_i) is positive and nonincreasing in i, Abel summation gives sum_{i<=r} phi'(x_i)(y_i - x_i) >= 0. Hence
sum_{i<=r} sigma_i(P)^q <= sum_{i<=r} prod_l sigma_i(W_l)^q. By Hoelder with exponents p_l/q
(sum_l q/p_l = 1; layers with p_l = infinity enter with a supremum) the right side is at most
prod_l (sum_{i<=r} sigma_i(W_l)^{p_l})^{q/p_l} <= prod_l n_l^q. This is the inequality.

Let equality hold. Equality in the first step forces x = y, that is

(1.2) sigma_i(P) = prod_l sigma_i(W_l), i <= r.

Equality in the Hoelder step makes the vectors (sigma_i(W_l)^{p_l})_{i<=r}, over finite p_l, proportional to one
vector, and sigma_i(W_l) = n_l for i <= r when p_l = infinity. Equality in the last step gives sigma_i(W_l) = 0 for
i > r when p_l < infinity. Normalising the common vector to sum 1 gives sigma_i(W_l) = n_l theta'_i^{1/p_l};
by (1.2), sigma_i(P) = Q theta'_i^S, so theta' = theta.

*Alignment.* For k <= r let E^0_k = span(v_1,...,v_k) and E^l_k = W_l E^{l-1}_k. On k-th exterior powers,
v_1^...^v_k is stretched by P by the factor prod_{i<=k} sigma_i(P) = prod_l prod_{i<=k} sigma_i(W_l), while the l-th
step stretches by at most ||Lambda^k W_l|| = prod_{i<=k} sigma_i(W_l). So every step is extremal: the unit
k-vector e of E^{l-1}_k satisfies |Lambda^k W_l e| = ||Lambda^k W_l|| > 0. Hence e is an eigenvector of
Lambda^k(W_l^T W_l) for its largest eigenvalue prod_{i<=k} sigma_i(W_l)^2 > 0, so E^{l-1}_k is invariant under
W_l^T W_l, and the eigenvalues there have the largest possible product, so they are
sigma_1(W_l)^2,...,sigma_k(W_l)^2. The spaces E^{l-1}_1 < ... < E^{l-1}_r are nested and invariant, so a
unit vector f^{l-1}_k of E^{l-1}_k orthogonal to E^{l-1}_{k-1} is an eigenvector with eigenvalue sigma_k(W_l)^2.
The vectors W_l f^{l-1}_k are mutually orthogonal, of length sigma_k(W_l), and W_l f^{l-1}_k lies in E^l_k
orthogonally to E^l_{k-1}. Start with f^0_i = v_i and define f^l_k = W_l f^{l-1}_k / sigma_k(W_l) inductively. This
gives (1.1); the second identity is W_l^T W_l f^{l-1}_k = sigma_k(W_l)^2 f^{l-1}_k. The composition maps v_i to
sigma_i(P) f^L_i, so f^L_i = u_i. If p_l < infinity, W_l has rank r, so it is the stated sum. QED

## 2. Part (1)

Let S > 0. By (0.1) and Lemma 3, ||P^eps(t)||_{1/S} <= (eps+t)^L. If S = 0 the same holds, because the operator norm
is submultiplicative. Let phi(delta) = min{||A||_{1/S} : ||A-M||_F <= delta||M||_F}. The (quasi-)norm is
continuous, so phi(delta) -> ||M||_{1/S} as delta -> 0. A hitting time t satisfies (eps+t)^L >= phi(delta), so
tau(eps,delta) >= phi(delta)^{1/L} - eps. Let eps -> 0, then delta -> 0: R >= 1. (The limit in delta exists in
[1,infinity], since tau increases as delta decreases.)

## 3. Part (2): the three cases give R = 1

Let M = sum_{i<=r} s_i u_i v_i^T, and choose orthonormal f^l_1,...,f^l_r in R^{h_l} with f^0_i = v_i, f^L_i = u_i; this is
possible since hidden widths are at least r.

**S > 0.** Put q = 1/S, theta_i = (s_i/||M||_q)^q and X_l = sum_i theta_i^{1/p_l} f^l_i (f^{l-1}_i)^T, so
||X_l||_{p_l} = 1 and P(X) = M/||M||_q. For W = tau X with 0 < tau < T_*,

(3.1) G_l = (1 - (tau/T_*)^L) tau^{L-1} ||M||_q sum_i theta_i^{2S-1/p_l} f^l_i (f^{l-1}_i)^T.

If p_l = infinity, X_l is a maximiser by Lemma 1(b). If p_l < infinity, by Lemma 1(a) the maximiser has singular values
proportional to theta_i^{(2S-1/p_l)/(p_l-1)}, and

(3.2) (2S - 1/p_l)/(p_l - 1) - 1/p_l = (2S - 1)/(p_l - 1).

So X_l is the maximiser if S = 1/2, and also if all s_i are equal (all theta_i are then equal). In both cases,
for 0 < eps <= T_*, W^eps(t) = min(eps+t, T_*) X is a solution from eps X (at T_* all G_l vanish, and velocity 0 is allowed). It reaches
M at time T_* - eps. So tau(eps,delta) <= T_* and R <= 1.

**S = 0.** Let w_i(t) = min(eps+t, s_i^{1/L}), eps < s_r^{1/L}, and W_l(t) = sum_i w_i(t) f^l_i (f^{l-1}_i)^T, with start
sum_i f^l_i (f^{l-1}_i)^T of operator norm 1. Then G_l = sum_i (s_i - w_i^L) w_i^{L-1} f^l_i (f^{l-1}_i)^T has nonzero
coefficients for t > 0 exactly for the modes still moving. While some mode moves, and except at the at most r times at
which a mode stops, dW_l/dt is the sum of f^l_i (f^{l-1}_i)^T over these modes, a maximiser by Lemma 1(b). After the last
arrival all G_l vanish, and velocity 0 is allowed. M is reached at s_1^{1/L} - eps = T_* - eps. So R <= 1.

## 4. Part (2): in all other cases R > 1

Let S > 0 and suppose R = 1. We show that S = 1/2 or all s_i are equal. Put T = T_*, q = 1/S.

As liminf_{eps->0} tau(eps,delta) is monotone in delta, it is at most T for each delta. So there are eps_n -> 0,
delta_n -> 0 and solutions W^n with W^n(0) = eps_n Wbar^n and ||M - P(W^n(t_n))||_F <= delta_n||M||_F for some
t_n <= T + 1/n. By Lemma 2 a subsequence converges to a solution W with W(0) = 0, and t_n -> t' <= T with
P(W(t')) = M. By (0.1), n_l(t') <= t', and Lemma 3 gives T^L = ||M||_q <= prod n_l(t') <= t'^L <= T^L. Hence
t' = T, all n_l(T) = T, and equality holds in Lemma 3 at W(T). Take f^l_i and theta_i = (s_i/||M||_q)^q from that lemma.

*Layers with p_l < infinity.* W_l(T) = T X_l with X_l = sum_i theta_i^{1/p_l} f^l_i (f^{l-1}_i)^T of norm 1. Let Y be a
norming functional: ||Y||_{p_l*} = 1, <Y,X_l> = 1. Then T = <Y,W_l(T)> = int_0^T <Y,dW_l/dt> dt with integrand at
most 1, so <Y,dW_l/dt> = 1 a.e. By strict convexity dW_l/dt = X_l a.e., and W_l(t) = t X_l on [0,T].

*Layers with p_l = infinity.* W_l(T) f^{l-1}_i = T f^l_i, and |dW_l/dt f^{l-1}_i| <= 1. Pairing with f^l_i and
integrating gives dW_l/dt f^{l-1}_i = f^l_i a.e., and then (dW_l/dt)^T f^l_i = f^{l-1}_i as in Lemma 1(b). So
W_l(t) f^{l-1}_i = t f^l_i and W_l(t)^T f^l_i = t f^{l-1}_i on [0,T].

Since S > 0 there is a layer j with p_j < infinity. Its range and co-range are spanned by the f^j_i and f^{j-1}_i, and all
other layers and their transposes act on the frames by the scalars t theta_i^{1/p_l}. Hence P(W(t)) = (t/T)^L M, and
G_j is given by (3.1) with l = j, tau = t. It is nonzero for 0 < t < T, so by Lemma 1(a) dW_j/dt is the unique maximiser,
with singular values proportional to theta_i^{(2S-1/p_j)/(p_j-1)}. But dW_j/dt = X_j has singular values
theta_i^{1/p_j} on the same vectors. By (3.2), theta_i^{(2S-1)/(p_j-1)} does not depend on i. So S = 1/2, or all theta_i,
and hence all s_i, are equal. With part (1), in every other case R > 1. This proves (2).

## 5. Critical tuples of J when S = 1/2

From here on S = 1/2. Lemma 3 with q = 2 gives

(5.1) ||P(W)||_F <= Q, hence J <= m.

The same applied to products with one factor replaced gives ||A_l X B_l||_F <= (Q/n_l) ||X||_{p_l} for W_l != 0.

**Lemma 4.** Let ||X_l||_{p_l} = 1 and G_l = A_l^T M B_l^T (formed from X), and suppose <G_l,X_l> = ||G_l||_{p_l*} for all l
and a = <M,P(X)> > 0. Then there is an orthogonal projection Pi commuting with M^T M such that
P(X) = M Pi/||M Pi||_F and a = ||M Pi||_F. Either M Pi = M, or a <= theta_M = (m^2 - s_r^2)^{1/2}.

*Proof.* Put N_l = (X_L...X_{l+1})^T M (X_l...X_1)^T for 0 <= l <= L. Then N_{l-1} = X_l^T G_l, N_l = G_l X_l^T,
N_0 = P^T M, N_L = M P^T. Moreover ||G_l||_{p_l*} = <G_l,X_l> = a > 0. By Lemma 1, with
G_l = sum g_i y_i z_i^T and X_l z_i = x_i y_i, X_l^T y_i = x_i z_i (x_i = 1 if p_l = infinity), we get
N_{l-1} = sum g_i x_i z_i z_i^T and N_l = sum g_i x_i y_i y_i^T. So all N_l are symmetric positive semidefinite with the
same nonzero eigenvalues. If p_l < infinity, lambda = g_i x_i satisfies x_i^{p_l} = (g_i/a)^{p_l*} = lambda/a. So in all
cases X_l maps the lambda-eigenspace of N_{l-1} (lambda > 0) onto that of N_l, as (lambda/a)^{1/p_l} times an isometry.
Also X_l maps ker N_{l-1} into ker N_l, since <X_l z,y_i> = x_i <z,z_i> = 0 there, and X_l vanishes on ker N_{l-1} if
p_l < infinity. Such a layer exists because S > 0. Composing, P vanishes on ker N_0, and on the lambda-eigenspace of N_0
it is (lambda/a)^{1/2} times an isometry onto the lambda-eigenspace of N_L.

Let Pi be the projection onto (ker N_0)^perp and z an eigenvector of N_0 with eigenvalue lambda > 0. The eigenspaces of
N_L are mutually orthogonal, so P^T P z = (lambda/a) z. Then lambda P z = N_L P z = M P^T P z = (lambda/a) M z, so
Mz = a P z. Hence M Pi = a P Pi = a P. Also M^T M z = a M^T P z = a N_0^T z = a lambda z, so Pi commutes with M^T M.
Finally a = <M,P> = <M,M Pi>/a = ||M Pi||_F^2/a, so a = ||M Pi||_F and P = M Pi/||M Pi||_F.

As Pi commutes with M^T M, m^2 - ||M Pi||_F^2 = tr(M^T M (1-Pi)) is a sum of eigenvalues of M^T M. It is 0, and then
M(1-Pi) = 0, or it is at least s_r^2. QED

## 6. Growth and near-monotonicity of J

**Lemma 5.** Along a solution of (I_1), at a.e. time at which all W_l != 0,

(6.1) a' >= sum_l (a - 2Q^2)/n_l,

and if moreover J >= 0, then J' >= -2 sum_l Q/n_l.

*Proof.* Let G_l = A_l^T (M-P) B_l^T and V_l = dW_l/dt. Then
a' = sum_l <M, A_l V_l B_l> = sum_l (<G_l,V_l> + <P,A_l V_l B_l>). First,
<G_l,V_l> = ||G_l||_{p_l*} >= <G_l,W_l>/n_l = <M-P,P>/n_l >= (a - Q^2)/n_l by (5.1). Second,
<P,A_l V_l B_l> >= -Q (Q/n_l). This gives (6.1). As n_l' <= 1 and J >= 0,
J' = a'/Q - J sum_l n_l'/n_l >= sum_l (J - 2Q)/n_l - J sum_l 1/n_l = -2 sum_l Q/n_l. QED

**Lemma 6.** Let eta > 0 and choose t_0 > 0 with (2t_0)^L <= eta/8. If 0 < eps <= t_0 and J(Wbar) >= theta_M + eta, every
solution W^eps satisfies, for 0 <= t <= t_0: all W_l != 0,
J >= theta_M + eta - 2(t+eps)^L, and a >= (eta/2)(t/2)^L.

*Proof.* Let [0,t_1) be the maximal interval in [0,t_0] on which all n_l > 0 and J >= eta/2; at t = 0 these hold with
J >= eta. On it n_l <= t+eps, so Q/n_l <= (t+eps)^{L-1}, and Lemma 5 gives
J >= theta_M + eta - 2(t+eps)^L >= 3 eta/4. Also 2Q <= 2(2t_0)^L <= eta/4 <= J/2, so 2Q^2 <= a/2, and (6.1) gives
a' >= (a/2) sum_l 1/n_l > 0. Thus a >= a(0) > 0 and Q >= a/m stays bounded below, so both conditions persist at t_1,
the second with room to spare. Hence t_1 = t_0, and the bounds hold on [0,t_0]. By the arithmetic-geometric mean
inequality, sum_l 1/n_l >= L Q^{-1/L} = L (J/a)^{1/L} >= L (eta/(2a))^{1/L}. So
(a^{1/L})' = (1/L) a^{1/L-1} a' >= (1/2)(eta/2)^{1/L}, and integration gives the last bound. QED

The bounds of Lemma 6 do not involve the sizes of the individual layers of Wbar.

## 7. Parts (3) and (4)

Put T = m^{1/L} (which is T_*). Let eps_n -> 0, let Wbar^n be starts with J(Wbar^n) >= theta_M + eta, and let W^n be
solutions from eps_n Wbar^n. By Lemma 2 pass to a subsequence converging locally uniformly to a solution W of (I_1) with
W(0) = 0. We show

(7.1) P(W(t)) = min(1, t^L/m) M for all t >= 0.

**Step 1 (bounds in the limit).** By (0.1) and Lemma 6, n_l(t) <= t for all t, and for 0 < t <= t_0:
a(t) >= (eta/2)(t/2)^L > 0 (so all W_l(t) != 0) and J(t) >= theta_M + eta - 2t^L > 0. By Lemma 5,
J' >= -2L t^{L-1}, so J + 2t^L is nondecreasing on (0,t_0]. Hence J(t) has a limit J_* as t -> 0+, with
theta_M + eta <= J_* <= m.

**Step 2 (blow-up).** For lambda > 0 let W^lambda(s) = W(lambda s)/lambda. Since
G_l(W(lambda s)) = lambda^{L-1} A_l^T (M - lambda^L P) B_l^T with the products formed from W^lambda(s), and a positive
factor does not change the maximisers, W^lambda solves (I_c) with c = lambda^L. Take any sequence lambda -> 0. By Lemma 2 a
subsequence converges locally uniformly to a solution Z of (I_0) with Z(0) = 0, n_l(s) <= s, a(s) >= (eta/2)(s/2)^L, and,
as J is invariant under scaling of layers, J(Z(s)) = J_* for all s > 0.

Along Z put G_l = A_l^T M B_l^T. Then a' = sum_l ||G_l||_{p_l*}, and a = <G_l,Z_l> <= ||G_l||_{p_l*} n_l. So
0 = Q J' = sum_l [ (||G_l||_{p_l*} - a/n_l) + (a/n_l)(1 - n_l') ] a.e.
All terms are nonnegative, so they vanish a.e.: n_l' = 1, hence n_l(s) = s, and <G_l,Z_l> = ||G_l||_{p_l*} n_l, for all s by
continuity. So X = Z(1) satisfies the hypotheses of Lemma 4 with a = J_* > theta_M. Therefore M Pi = M, J_* = m, and
P(Z(1)) = M/m. Since P(Z(1)) is the limit of P(W(lambda))/lambda^L and the sequence was arbitrary,

(7.2) P(W(t))/t^L -> M/m as t -> 0+.

**Step 3 (comparison up to T).** Let f(t) = (1/2)||M - P(W(t))||_F^2 and g(t) = (1/2)(m - t^L)^2. For a.e. t,
f' = -sum_l ||G_l||_{p_l*}. Now <M-P,P> = <G_l,W_l> <= ||G_l||_{p_l*} n_l <= t ||G_l||_{p_l*}, so, whatever the sign of
<M-P,P>, f' <= -(L/t)<M-P,P>. Since <M-P,P> = a - ||P||_F^2 = m^2/2 - f - ||P||_F^2/2 and ||P||_F <= t^L,

f' <= (L/t)(f - m^2/2 + t^{2L}/2).

The function g satisfies this with equality. So ((f-g)/t^L)' <= 0 a.e. on (0,T], and (f-g)/t^L is nonincreasing. By (7.2)
(f-g)/t^L = m - a/t^L + (||P||_F^2 - t^{2L})/(2t^L) -> 0 as t -> 0+. Hence f <= g on (0,T], that is
||M-P||_F <= m - t^L. But ||P||_F <= t^L, so ||M||_F <= ||M-P||_F + ||P||_F <= m, with equality throughout. Equality in the
triangle inequality gives P = (t^L/m) M on (0,T]. At t = T, f = 0; as f' <= 0, f = 0 afterwards. This is (7.1).

**Step 4 (uniform convergence).** In (4) the errors are elements of [0,infinity], and the supremum over an empty family is
0. By (5.1) J(Wbar) <= m, and the tuple X of Section 3 is a start with J(X) = m. So, with Lemma 2a, the family of starts and
solutions in (4) is nonempty if and only if eta <= m - theta_M; for larger eta the supremum is 0 for every eps, and there is
nothing to prove. Suppose (4) fails. Then there are gamma > 0, eps_n -> 0, starts Wbar^n with
J >= theta_M + eta, and solutions W^n with sup_{t>=0} ||P(W^n(t)) - min(1,t^L/m)M||_F >= gamma. Pass to the subsequence
above. By (7.1) P(W^n) converges uniformly on [0,T] to min(1,t^L/m)M, so ||M - P(W^n(T))||_F -> 0. Along each solution
||M-P||_F is nonincreasing, so ||M - P(W^n(t))||_F <= ||M - P(W^n(T))||_F for t >= T. The supremum over t >= 0 tends
to 0, a contradiction. This proves (4). Part (3) follows: given Wbar with J(Wbar) > theta_M, take eta = J(Wbar) - theta_M.

**Step 5 (the set of starts).** The tuple X of Section 3 with S = 1/2 has J(X) = m > theta_M. J is continuous on tuples
with nonzero layers and invariant under scaling, so {W : all W_l != 0, ||W_l||_{p_l} < 1, J(W) > theta_M} is open,
contains X/2, and consists of starts.

## 8. Part (5)

Let S = 1/2, r >= 2, b = theta_M = (s_1^2+...+s_{r-1}^2)^{1/2} > 0, M' = sum_{i<r} s_i u_i v_i^T, and
X_l = sum_{i<r} (s_i/b)^{2/p_l} f^l_i (f^{l-1}_i)^T. Then ||X_l||_{p_l} = 1, P(X) = M'/b and J(X) = <M,M'>/b = b = theta_M. For
W = tau X, 0 < tau < b^{1/L}, we have M - P = (1 - tau^L/b)M' + s_r u_r v_r^T. The last term contributes nothing to any
G_l: if l > 1, B_l v_r = 0 since X_1 v_r = 0; if l = 1 < L, A_1^T u_r = 0 since X_L^T u_r = 0. So G_l is the matrix (3.1) for
the target M', and by (3.2) with S = 1/2, X_l is a maximiser. At tau = b^{1/L} all G_l vanish, so velocity 0 is allowed. Thus
W^eps(t) = min(eps+t, b^{1/L}) X is a solution for 0 < eps < b^{1/L}. As u_r^T P^eps(t) v_r = 0,
||P^eps(t) - M||_F >= s_r for all t >= 0. The limit curve in (3) equals M for t >= T, so the convergence in (3) fails. QED

## 9. Why no counterexample exists, and what was tested

The rigidity in Section 4 is the obstruction. A solution attaining the speed limit in the limit eps -> 0 must be the straight
ray tX in every layer with finite exponent, and by (3.2) a straight ray solves the inclusion only if (2S-1) log(s_i/s_j) = 0
for all i, j. The freedom that might have produced a counterexample does not help: zero starts, arbitrary velocities where
G_l = 0, and non-unique solutions in layers with p_l = infinity are all covered by Lemma 2 and Section 4.

`verify.py` checks (3.2) and the comparison identity symbolically. It tests in floating point the explicit solutions, Lemma 3
(inequality), Lemma 4 on tuples built from mode subsets, (6.1) and the inequality of Step 3 on random data, and it
integrates the flow from unaligned, unbalanced starts. From random starts it also follows the flow (I_0), with every layer
rescaled to norm 1 after each step, and compares the final J with the values ||M Pi||_F of Lemma 4. Lemma 3 (inequality),
(6.1) and the inequality of Step 3 are the only inequalities it samples on random data. It does not test the lower bound for J'
in Lemma 5 or the bounds of Lemma 6; these rest on their proofs alone. It also searches balanced aligned two-mode starts for singular values
(2,1). The best hitting time divided by T_* (delta = 0.002) was about 0.999 for p = (4,4), 1.018 for (8,8), 1.053 for (3,3),
1.265 for (2,2) and 1.396 for (2,2,2). These numbers illustrate the theorem; the proof does not use them, and they are not
computed values of R. For fixed eps and delta, tau(eps,delta) is the infimum over all starts and all solutions. R is the
iterated limit of tau(eps,delta)/T_*, first as eps -> 0 and then as delta -> 0.
Both limits exist. For 0 < eps' < eps and a start Wbar the tuple (eps'/eps) Wbar is a start too, and eps times it is
eps' Wbar. So tau(eps',delta) >= tau(eps,delta), and tau(eps,delta) does not decrease as eps decreases. It does not
decrease as delta decreases either.

## 10. Relation to earlier work

For equal exponents in every layer and spectrally aligned balanced starts, the critical exponent 2L (that is, S = 1/2) was
found by Moshtaghifar, Garrod, Schmidt and Thrampoulidis (OPT 2026, paper 126). For S = 0, Vasudeva et al.
(arXiv:2510.22980, Proposition 4) treat spectral descent with finite steps, from aligned layers that start with one common
number between 0 and 1 as all their singular values. In the update in their proof, a mode below its final level grows by the step size
until it reaches or crosses this level. The solution for S = 0 in Section 3 has this growth in continuous time, and there each
mode stops exactly at its level. Kang et al. (arXiv:2602.06385, Theorem 4.1) treat a smoothed flow with two factors, in a
joint limit of small start and small smoothing. The product inequality
in Lemma 3 is the noncommutative Hoelder inequality used by Shang, Liu and Cheng (arXiv:1606.00668). The results here concern
all starts, layer-dependent exponents, the strict loss R > 1, and convergence without alignment or balance.

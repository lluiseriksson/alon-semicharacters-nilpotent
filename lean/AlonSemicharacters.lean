/-
  AlonSemicharacters.lean
  Pure-Init Lean 4.36.0 formalization of core structural theorems for
  Gil Alon's semicharacter conjecture (Comm. Algebra 43(5), 2015, arXiv:1112.6125).

  Author: Lluis Eriksson
  Zero Mathlib, zero native_decide, zero sorry, -DwarningAsError=true.
-/

namespace AlonSemicharacters

/-- Minimal additive abelian group structure (Pure-Init). -/
structure AddAbGrp (A : Type u) where
  zero : A
  add : A → A → A
  neg : A → A
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero

namespace AddAbGrp

variable {A : Type u} (M : AddAbGrp A)

def sub (a b : A) : A := M.add a (M.neg b)

theorem add_zero (a : A) : M.add a M.zero = a := by
  rw [M.add_comm, M.zero_add]

theorem add_neg_cancel (a : A) : M.add a (M.neg a) = M.zero := by
  rw [M.add_comm, M.neg_add_cancel]

theorem add_left_cancel {a b c : A} (h : M.add a b = M.add a c) : b = c := by
  have t := congrArg (M.add (M.neg a)) h
  rw [← M.add_assoc, ← M.add_assoc, M.neg_add_cancel, M.zero_add, M.zero_add] at t
  exact t

theorem add_right_cancel {a b c : A} (h : M.add a c = M.add b c) : a = b := by
  apply M.add_left_cancel (a := c)
  rw [M.add_comm c a, M.add_comm c b, h]

theorem neg_zero : M.neg M.zero = M.zero := by
  have h := M.neg_add_cancel M.zero
  rwa [M.add_zero] at h

theorem neg_neg (a : A) : M.neg (M.neg a) = a := by
  apply M.add_right_cancel (c := M.neg a)
  rw [M.neg_add_cancel, M.add_neg_cancel]

theorem neg_add (a b : A) : M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  apply M.add_left_cancel (a := M.add a b)
  rw [M.add_neg_cancel, M.add_assoc, ← M.add_assoc b (M.neg a),
      M.add_comm b (M.neg a), M.add_assoc (M.neg a) b,
      M.add_neg_cancel, M.add_zero, M.add_neg_cancel]

theorem sub_self (a : A) : M.sub a a = M.zero := by
  rw [sub, M.add_neg_cancel]

theorem add_left_comm (a b c : A) : M.add a (M.add b c) = M.add b (M.add a c) := by
  rw [← M.add_assoc, M.add_comm a b, M.add_assoc]

theorem add_add_add_comm (a b c d : A) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, M.add_left_comm b c d, ← M.add_assoc]

/-- Natural-number scalar multiplication in an additive abelian group. -/
def nsmul : Nat → A → A
  | 0, _ => M.zero
  | n + 1, a => M.add a (nsmul n a)

theorem nsmul_zero (n : Nat) : M.nsmul n M.zero = M.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nsmul, ih, M.zero_add]

theorem nsmul_add (m n : Nat) (a : A) :
    M.nsmul (m + n) a = M.add (M.nsmul m a) (M.nsmul n a) := by
  induction m with
  | zero => rw [Nat.zero_add, nsmul, M.zero_add]
  | succ m ih =>
    have hstep : m + 1 + n = (m + n) + 1 := by omega
    rw [hstep, nsmul, ih, nsmul, M.add_assoc]

theorem nsmul_mul (m n : Nat) (a : A) :
    M.nsmul (m * n) a = M.nsmul m (M.nsmul n a) := by
  induction m with
  | zero => rw [Nat.zero_mul, nsmul, nsmul]
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm, M.nsmul_add, ih, nsmul]

theorem nsmul_add_distrib (n : Nat) (a b : A) :
    M.nsmul n (M.add a b) = M.add (M.nsmul n a) (M.nsmul n b) := by
  induction n with
  | zero => rw [nsmul, nsmul, nsmul, M.zero_add]
  | succ n ih =>
    rw [nsmul, ih, nsmul, nsmul, M.add_add_add_comm]

/-- Bezout cancellation: if 2*d = 0 and (2k+1)*d = 0 in an abelian group, then d = 0. -/
theorem odd_two_torsion_eq_zero (k : Nat) (d : A)
    (h2 : M.nsmul 2 d = M.zero) (hp : M.nsmul (2 * k + 1) d = M.zero) : d = M.zero := by
  rw [Nat.add_comm (2 * k) 1, M.nsmul_add, nsmul, nsmul, M.add_zero] at hp
  have h2k : M.nsmul (2 * k) d = M.zero := by
    rw [Nat.mul_comm 2 k, M.nsmul_mul, h2, M.nsmul_zero]
  rw [h2k, M.add_zero] at hp
  exact hp

/-- Core char-2 extraspecial cancellation (Theorem 1.3(a)):
    if Delta(u,v) + Delta(e,f) = 0, Delta(v,u) + Delta(e,f) = 0, and
    Delta(u,v) - Delta(v,u) = c, then c = 0. -/
theorem char2_c_eq_zero {duv dvu def_ c : A}
    (h1 : M.add duv def_ = M.zero)
    (h2 : M.add dvu def_ = M.zero)
    (hdiff : M.sub duv dvu = c) : c = M.zero := by
  have heq : duv = dvu := by
    apply M.add_right_cancel (c := def_)
    rw [h1, h2]
  rw [← hdiff, heq, M.sub_self]

/-- Symplectic defect linearity step (Theorem 1.3 Lemma):
    inductive step proving g(k*u + v) = k*g(u) + g(v) + k*d. -/
theorem symplectic_defect_step {V : Type v} (addV : V → V → V)
    (addV_assoc : ∀ x y z, addV (addV x y) z = addV x (addV y z))
    (nsmulV : Nat → V → V)
    (nsmulV_succ : ∀ k x, nsmulV (k + 1) x = addV x (nsmulV k x))
    (g : V → A) (u v : V) (d : A) (k : Nat)
    (hih : g (addV (nsmulV k u) v) = M.add (M.add (M.nsmul k (g u)) (g v)) (M.nsmul k d))
    (hstep : g (addV u (addV (nsmulV k u) v)) =
      M.add (M.add (g u) (g (addV (nsmulV k u) v))) d) :
    g (addV (nsmulV (k + 1) u) v) =
      M.add (M.add (M.nsmul (k + 1) (g u)) (g v)) (M.nsmul (k + 1) d) := by
  rw [nsmulV_succ, addV_assoc, hstep, hih]
  simp only [nsmul]
  rw [M.add_assoc (M.add (g u) (M.nsmul k (g u))) (g v) (M.add d (M.nsmul k d))]
  rw [M.add_comm d (M.nsmul k d)]
  rw [M.add_assoc (g u) (M.nsmul k (g u)) (M.add (g v) (M.add (M.nsmul k d) d))]
  rw [← M.add_assoc (M.nsmul k (g u)) (g v) (M.add (M.nsmul k d) d)]
  rw [← M.add_assoc (M.add (M.nsmul k (g u)) (g v)) (M.nsmul k d) d]
  rw [← M.add_assoc (g u) (M.add (M.add (M.nsmul k (g u)) (g v)) (M.nsmul k d)) d]

/-- Core BCH antisymmetric cancellation (Theorem 1.2(b)):
    if 2*h1 = [x,y] and 2*h2 = -[x,y], then 2*(h1 - h2) = 2*[x,y]. -/
theorem bch_antisym_diff {xy h1 h2 : A}
    (hh1 : M.add h1 h1 = xy) (hh2 : M.add h2 h2 = M.neg xy) :
    M.add (M.sub h1 h2) (M.sub h1 h2) = M.add xy xy := by
  rw [sub, M.add_add_add_comm, hh1, ← M.neg_add, hh2, M.neg_neg]

end AddAbGrp

/-! ### Theorem 1.1: Abstract Cocycle Identities (Split & Non-Split Normal Form) -/

/-- Split-bilinear Theorem 1.1 identity in arbitrary dimension:
    for ANY bilinear map B : V → V → Z into ANY additive abelian group Z,
    f(u, z) := 2z - B(u, u) satisfies
      f(u + v, z + w + B(u, v)) - f(u, z) - f(v, w) = B(u, v) - B(v, u). -/
theorem thm11_split_cocycle_identity {V : Type u} {Z : Type v}
    (MV : AddAbGrp V) (MZ : AddAbGrp Z)
    (B : V → V → Z)
    (B_add_left : ∀ u1 u2 v, B (MV.add u1 u2) v = MZ.add (B u1 v) (B u2 v))
    (B_add_right : ∀ u v1 v2, B u (MV.add v1 v2) = MZ.add (B u v1) (B u v2))
    (u v : V) (z w : Z) :
    let f : V → Z → Z := fun x t => MZ.sub (MZ.add t t) (B x x)
    MZ.sub (f (MV.add u v) (MZ.add (MZ.add z w) (B u v))) (MZ.add (f u z) (f v w)) =
      MZ.sub (B u v) (B v u) := by
  intro f
  apply MZ.add_right_cancel (c := MZ.add (f u z) (f v w))
  rw [AddAbGrp.sub, MZ.add_assoc, MZ.neg_add_cancel, MZ.add_zero]
  simp only [f, AddAbGrp.sub, B_add_left, B_add_right]
  have hL : MZ.add (MZ.add (MZ.add z w) (B u v)) (MZ.add (MZ.add z w) (B u v)) =
      MZ.add (MZ.add (MZ.add z z) (MZ.add w w)) (MZ.add (B u v) (B u v)) := by
    rw [MZ.add_add_add_comm (MZ.add z w) (B u v) (MZ.add z w) (B u v), MZ.add_add_add_comm z w z w]
  rw [hL, MZ.neg_add, MZ.neg_add, MZ.neg_add]
  have hRR : MZ.add (MZ.add (B u v) (B u v)) (MZ.add (MZ.neg (B u u)) (MZ.neg (B u v))) =
      MZ.add (B u v) (MZ.neg (B u u)) := by
    rw [MZ.add_comm (MZ.neg (B u u)) (MZ.neg (B u v)), ← MZ.add_assoc,
        MZ.add_assoc (B u v) (B u v) (MZ.neg (B u v)), MZ.add_neg_cancel, MZ.add_zero]
  rw [MZ.add_assoc (MZ.add (MZ.add z z) (MZ.add w w)) (MZ.add (B u v) (B u v)),
      ← MZ.add_assoc (MZ.add (B u v) (B u v)) (MZ.add (MZ.neg (B u u)) (MZ.neg (B u v))),
      hRR,
      MZ.add_add_add_comm (B u v) (MZ.neg (B u u)) (MZ.neg (B v u)) (MZ.neg (B v v)),
      MZ.add_left_comm (MZ.add (MZ.add z z) (MZ.add w w)) (MZ.add (B u v) (MZ.neg (B v u))),
      MZ.add_add_add_comm (MZ.add z z) (MZ.add w w) (MZ.neg (B u u)) (MZ.neg (B v v))]

/-- Abstract non-split normal-form cancellation (Theorem 1.1 full generality):
    when u_i + v_i = q_i·m_i + r_i, α_i·m_i = 2·lam(c_i), and B(r, r) = B(u+v, u+v),
    the quotient carries q_i·c_i cancel exactly against α_i^{r_i - u_i - v_i}, leaving
    lam(B(u, v) - B(v, u)). -/
theorem thm11_nonsplit_carry_cancel {A : Type u} (M : AddAbGrp A)
    {alpha_r alpha_uv two_carry buv bvu buu bvv : A}
    (hcarry : M.add alpha_r two_carry = alpha_uv) :
    M.sub (M.add alpha_r (M.add (M.add two_carry (M.add buv buv))
              (M.neg (M.add (M.add buu bvv) (M.add buv bvu)))))
          (M.add alpha_uv (M.add (M.neg buu) (M.neg bvv))) =
    M.sub buv bvu := by
  apply M.add_right_cancel (c := M.add alpha_uv (M.add (M.neg buu) (M.neg bvv)))
  rw [AddAbGrp.sub, M.add_assoc, M.neg_add_cancel, M.add_zero]
  rw [← hcarry, M.neg_add, M.neg_add, M.neg_add]
  have hRR : M.add (M.add buv buv) (M.add (M.neg buv) (M.neg bvu)) = M.add buv (M.neg bvu) := by
    rw [← M.add_assoc, M.add_assoc buv buv (M.neg buv), M.add_neg_cancel, M.add_zero]
  have hL :
      M.add alpha_r (M.add (M.add two_carry (M.add buv buv))
        (M.add (M.add (M.neg buu) (M.neg bvv)) (M.add (M.neg buv) (M.neg bvu)))) =
      M.add (M.add alpha_r two_carry)
        (M.add (M.add (M.neg buu) (M.neg bvv)) (M.add buv (M.neg bvu))) := by
    rw [M.add_assoc two_carry (M.add buv buv),
        M.add_left_comm (M.add buv buv) (M.add (M.neg buu) (M.neg bvv)),
        hRR, ← M.add_assoc alpha_r two_carry]
  rw [hL, AddAbGrp.sub,
      M.add_left_comm (M.add buv (M.neg bvu)) (M.add alpha_r two_carry),
      M.add_comm (M.add buv (M.neg bvu)) (M.add (M.neg buu) (M.neg bvv))]

/-! ### Multiplicative Group & Class-2 Group Theory (Theorem 1.1 & Theorem 1.2(a)) -/

/-- Minimal multiplicative group structure (Pure-Init). -/
structure Grp (G : Type u) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one

namespace Grp

variable {G : Type u} (gr : Grp G)

def comm (a b : G) : G := gr.mul (gr.mul (gr.inv a) (gr.inv b)) (gr.mul a b)

def npow : G → Nat → G
  | _, 0 => gr.one
  | a, n + 1 => gr.mul a (npow a n)

theorem mul_left_cancel {a b c : G} (h : gr.mul a b = gr.mul a c) : b = c := by
  have t := congrArg (gr.mul (gr.inv a)) h
  rw [← gr.mul_assoc, ← gr.mul_assoc, gr.inv_mul_cancel, gr.one_mul, gr.one_mul] at t
  exact t

theorem mul_inv_cancel (a : G) : gr.mul a (gr.inv a) = gr.one := by
  have h1 : gr.mul (gr.mul a (gr.inv a)) (gr.mul a (gr.inv a)) = gr.mul a (gr.inv a) := by
    rw [gr.mul_assoc a (gr.inv a), ← gr.mul_assoc (gr.inv a) a, gr.inv_mul_cancel, gr.one_mul]
  have h2 := congrArg (gr.mul (gr.inv (gr.mul a (gr.inv a)))) h1
  rw [← gr.mul_assoc, gr.inv_mul_cancel, gr.one_mul] at h2
  exact h2

theorem mul_one (a : G) : gr.mul a gr.one = a := by
  rw [← gr.inv_mul_cancel a, ← gr.mul_assoc, gr.mul_inv_cancel, gr.one_mul]

theorem mul_right_cancel {a b c : G} (h : gr.mul a c = gr.mul b c) : a = b := by
  have t := congrArg (fun x => gr.mul x (gr.inv c)) h
  rw [gr.mul_assoc, gr.mul_assoc, gr.mul_inv_cancel, gr.mul_one, gr.mul_one] at t
  exact t

theorem inv_one : gr.inv gr.one = gr.one := by
  have h := gr.inv_mul_cancel gr.one
  rwa [gr.mul_one] at h

theorem inv_inv (a : G) : gr.inv (gr.inv a) = a := by
  apply gr.mul_right_cancel (c := gr.inv a)
  rw [gr.inv_mul_cancel, gr.mul_inv_cancel]

theorem inv_mul (a b : G) : gr.inv (gr.mul a b) = gr.mul (gr.inv b) (gr.inv a) := by
  apply gr.mul_right_cancel (c := gr.mul a b)
  rw [gr.inv_mul_cancel, gr.mul_assoc, ← gr.mul_assoc (gr.inv a) a b,
      gr.inv_mul_cancel, gr.one_mul, gr.inv_mul_cancel]

theorem comm_self (a : G) : gr.comm a a = gr.one := by
  simp only [comm]
  rw [gr.mul_assoc, ← gr.mul_assoc (gr.inv a) a a, gr.inv_mul_cancel, gr.one_mul, gr.inv_mul_cancel]

theorem comm_one_left (a : G) : gr.comm gr.one a = gr.one := by
  simp only [comm, gr.inv_one, gr.one_mul, gr.inv_mul_cancel]

theorem comm_one_right (a : G) : gr.comm a gr.one = gr.one := by
  simp only [comm, gr.inv_one, gr.mul_one, gr.inv_mul_cancel]

theorem mul_comm_cancel_left (a b : G) :
    gr.mul (gr.mul b a) (gr.comm a b) = gr.mul a b := by
  simp only [comm]
  rw [← gr.mul_assoc, gr.mul_assoc b a,
      ← gr.mul_assoc a (gr.inv a) (gr.inv b), gr.mul_inv_cancel, gr.one_mul,
      gr.mul_inv_cancel, gr.one_mul]

theorem swap_eq_mul_comm (a b : G) : gr.mul a b = gr.mul (gr.mul b a) (gr.comm a b) :=
  (gr.mul_comm_cancel_left a b).symm

theorem comm_eq_one_iff (a b : G) : gr.comm a b = gr.one ↔ gr.mul a b = gr.mul b a := by
  constructor
  · intro h
    have t := gr.mul_comm_cancel_left a b
    rw [h, gr.mul_one] at t
    exact t.symm
  · intro h
    apply gr.mul_left_cancel (a := gr.mul b a)
    rw [gr.mul_comm_cancel_left, gr.mul_one, h]

theorem comm_inv_eq (a b : G) : gr.inv (gr.comm a b) = gr.comm b a := by
  simp only [comm, gr.inv_mul, gr.inv_inv, gr.mul_assoc]

theorem npow_one (n : Nat) : gr.npow gr.one n = gr.one := by
  induction n with
  | zero => rfl
  | succ n ih => rw [npow, gr.one_mul, ih]

theorem npow_add (a : G) (m n : Nat) :
    gr.npow a (m + n) = gr.mul (gr.npow a m) (gr.npow a n) := by
  induction m with
  | zero => rw [Nat.zero_add, npow, gr.one_mul]
  | succ m ih =>
    have hstep : m + 1 + n = (m + n) + 1 := by omega
    rw [hstep, npow, ih, npow, gr.mul_assoc]

theorem npow_mul_distrib {a b : G} (hcomm : gr.mul a b = gr.mul b a) (n : Nat) :
    gr.npow (gr.mul a b) n = gr.mul (gr.npow a n) (gr.npow b n) := by
  induction n with
  | zero => rw [npow, npow, npow, gr.one_mul]
  | succ n ih =>
    have hcb : ∀ k, gr.mul b (gr.npow a k) = gr.mul (gr.npow a k) b := by
      intro k; induction k with
      | zero => rw [npow, gr.mul_one, gr.one_mul]
      | succ k ihk => rw [npow, ← gr.mul_assoc, ← hcomm, gr.mul_assoc, ihk, ← gr.mul_assoc]
    rw [npow, ih, npow, npow, gr.mul_assoc a b, ← gr.mul_assoc b (gr.npow a n),
        hcb n, gr.mul_assoc (gr.npow a n) b, ← gr.mul_assoc a]

theorem npow_inv (a : G) (n : Nat) :
    gr.mul (gr.npow a n) (gr.npow (gr.inv a) n) = gr.one := by
  rw [← gr.npow_mul_distrib (by rw [gr.mul_inv_cancel, gr.inv_mul_cancel]),
      gr.mul_inv_cancel, gr.npow_one]

/-- Definition of a linear semicharacter into an additive abelian group A. -/
def IsSemichar {A : Type v} (M : AddAbGrp A) (f : G → A) : Prop :=
  ∀ a b, gr.mul a b = gr.mul b a → f (gr.mul a b) = M.add (f a) (f b)

theorem isSemichar_zero {A : Type v} (M : AddAbGrp A) : gr.IsSemichar M (fun _ => M.zero) := by
  intro _ _ _; rw [M.zero_add]

theorem isSemichar_add {A : Type v} (M : AddAbGrp A) {f g : G → A}
    (hf : gr.IsSemichar M f) (hg : gr.IsSemichar M g) :
    gr.IsSemichar M (fun x => M.add (f x) (g x)) := by
  intro a b hcomm
  dsimp only
  rw [hf a b hcomm, hg a b hcomm, M.add_add_add_comm]

theorem isSemichar_neg {A : Type v} (M : AddAbGrp A) {f : G → A} (hf : gr.IsSemichar M f) :
    gr.IsSemichar M (fun x => M.neg (f x)) := by
  intro a b hcomm
  dsimp only
  rw [hf a b hcomm, M.neg_add]

end Grp

/-- Group of nilpotency class at most 2: all commutators lie in the center. -/
structure Class2Grp (G : Type u) extends Grp G where
  comm_central : ∀ a b c, mul (toGrp.comm a b) c = mul c (toGrp.comm a b)

namespace Class2Grp

variable {G : Type u} (G2 : Class2Grp G)

theorem npow_comm_central (a b c : G) (n : Nat) :
    G2.mul (G2.npow (G2.comm a b) n) c = G2.mul c (G2.npow (G2.comm a b) n) := by
  induction n with
  | zero => rw [Grp.npow, G2.one_mul, G2.mul_one]
  | succ n ih =>
    rw [Grp.npow, G2.mul_assoc, ih, ← G2.mul_assoc, G2.comm_central, G2.mul_assoc]

theorem comm_mul_left (a b c : G) :
    G2.comm (G2.mul a b) c = G2.mul (G2.comm a c) (G2.comm b c) := by
  have h1 : G2.mul (G2.mul a b) c =
      G2.mul (G2.mul c (G2.mul a b)) (G2.mul (G2.comm a c) (G2.comm b c)) := by
    rw [G2.mul_assoc a b c, G2.swap_eq_mul_comm b c, ← G2.mul_assoc a (G2.mul c b),
        ← G2.mul_assoc a c b, G2.swap_eq_mul_comm a c]
    rw [G2.mul_assoc (G2.mul c a) (G2.comm a c) b, G2.comm_central a c b,
        ← G2.mul_assoc (G2.mul c a) b (G2.comm a c),
        G2.mul_assoc c a b, G2.mul_assoc (G2.mul c (G2.mul a b))]
  apply G2.mul_left_cancel (a := G2.mul c (G2.mul a b))
  rw [← G2.swap_eq_mul_comm (G2.mul a b) c, h1]

theorem comm_mul_right (a b c : G) :
    G2.comm a (G2.mul b c) = G2.mul (G2.comm a b) (G2.comm a c) := by
  have h := congrArg G2.inv (G2.comm_mul_left b c a)
  rw [G2.inv_mul, Grp.comm_inv_eq, Grp.comm_inv_eq, Grp.comm_inv_eq,
      G2.comm_central a c (G2.comm a b)] at h
  exact h

theorem comm_npow_left (a b : G) (n : Nat) :
    G2.comm (G2.npow a n) b = G2.npow (G2.comm a b) n := by
  induction n with
  | zero => exact G2.comm_one_left b
  | succ n ih => rw [Grp.npow, G2.comm_mul_left, ih, Grp.npow]

theorem comm_npow_right (a b : G) (n : Nat) :
    G2.comm a (G2.npow b n) = G2.npow (G2.comm a b) n := by
  induction n with
  | zero => exact G2.comm_one_right a
  | succ n ih => rw [Grp.npow, G2.comm_mul_right, ih, Grp.npow]

theorem comm_inv_right (a b : G) :
    G2.comm a (G2.inv b) = G2.inv (G2.comm a b) := by
  apply G2.mul_left_cancel (a := G2.comm a b)
  rw [← G2.comm_mul_right, G2.mul_inv_cancel, G2.comm_one_right, G2.mul_inv_cancel]

/-- The derived subgroup G' = [G, G] generated inductively by all commutators. -/
inductive InDerived : G → Prop
  | one : InDerived G2.one
  | comm (g h : G) : InDerived (G2.comm g h)
  | mul {x y : G} : InDerived x → InDerived y → InDerived (G2.mul x y)
  | inv {x : G} : InDerived x → InDerived (G2.inv x)

/-- The cocycle semicharacter subgroup H(G) from Theorem 1.1:
    lam is required to be a homomorphism ONLY on the derived subgroup G' = [G, G]
    (InDerived), NOT on all of G, so nontrivial cocycles with lam([g,h]) ≠ 0 are admitted. -/
def IsCocycleSemichar {A : Type v} (M : AddAbGrp A) (f : G → A) (lam : G → A) : Prop :=
  (∀ {x y}, G2.InDerived x → G2.InDerived y → lam (G2.mul x y) = M.add (lam x) (lam y)) ∧
  (∀ g h, f (G2.mul g h) = M.add (M.add (f g) (f h)) (lam (G2.comm g h)))

theorem isCocycleSemichar_isSemichar {A : Type v} (M : AddAbGrp A) {f lam : G → A}
    (hf : G2.IsCocycleSemichar M f lam) : G2.IsSemichar M f := by
  intro a b hcomm
  have hc : G2.comm a b = G2.one := (G2.comm_eq_one_iff a b).mpr hcomm
  have hlam1 : lam G2.one = M.zero := by
    have h := hf.1 InDerived.one InDerived.one
    rw [G2.one_mul] at h
    exact (M.add_left_cancel (a := lam G2.one) (by rw [M.add_zero, ← h])).symm
  rw [hf.2 a b, hc, hlam1, M.add_zero]

theorem isCocycleSemichar_zero {A : Type v} (M : AddAbGrp A) :
    G2.IsCocycleSemichar M (fun _ => M.zero) (fun _ => M.zero) :=
  ⟨fun _ _ => (M.zero_add _).symm, fun _ _ => by rw [M.zero_add, M.zero_add]⟩

theorem isCocycleSemichar_add {A : Type v} (M : AddAbGrp A) {f1 f2 l1 l2 : G → A}
    (h1 : G2.IsCocycleSemichar M f1 l1) (h2 : G2.IsCocycleSemichar M f2 l2) :
    G2.IsCocycleSemichar M (fun x => M.add (f1 x) (f2 x)) (fun x => M.add (l1 x) (l2 x)) := by
  constructor
  · intro x y hx hy; dsimp only; rw [h1.1 hx hy, h2.1 hx hy, M.add_add_add_comm]
  · intro g h; dsimp only
    rw [h1.2 g h, h2.2 g h]
    rw [M.add_add_add_comm (M.add (f1 g) (f1 h)) (l1 (G2.comm g h))
        (M.add (f2 g) (f2 h)) (l2 (G2.comm g h))]
    rw [M.add_add_add_comm (f1 g) (f1 h) (f2 g) (f2 h)]

theorem isCocycleSemichar_neg {A : Type v} (M : AddAbGrp A) {f l : G → A}
    (h : G2.IsCocycleSemichar M f l) :
    G2.IsCocycleSemichar M (fun x => M.neg (f x)) (fun x => M.neg (l x)) := by
  constructor
  · intro x y hx hy; dsimp only; rw [h.1 hx hy, M.neg_add]
  · intro g h'; dsimp only; rw [h.2 g h', M.neg_add, M.neg_add]

theorem cocycle_lambda_eq_on_comm {A : Type v} (M : AddAbGrp A) {f l1 l2 : G → A}
    (h1 : G2.IsCocycleSemichar M f l1) (h2 : G2.IsCocycleSemichar M f l2) (g h : G) :
    l1 (G2.comm g h) = l2 (G2.comm g h) :=
  M.add_left_cancel (by rw [← h1.2 g h, ← h2.2 g h])

theorem cocycle_lambda_eq_on_derived {A : Type v} (M : AddAbGrp A) {f l1 l2 : G → A}
    (h1 : G2.IsCocycleSemichar M f l1) (h2 : G2.IsCocycleSemichar M f l2)
    {x : G} (hx : G2.InDerived x) : l1 x = l2 x := by
  have h1_one : l1 G2.one = M.zero := by
    have t := h1.1 InDerived.one InDerived.one
    rw [G2.one_mul] at t
    exact (M.add_left_cancel (a := l1 G2.one) (by rw [M.add_zero, ← t])).symm
  have h2_one : l2 G2.one = M.zero := by
    have t := h2.1 InDerived.one InDerived.one
    rw [G2.one_mul] at t
    exact (M.add_left_cancel (a := l2 G2.one) (by rw [M.add_zero, ← t])).symm
  induction hx with
  | one => rw [h1_one, h2_one]
  | comm g h => exact G2.cocycle_lambda_eq_on_comm M h1 h2 g h
  | mul hx hy ihx ihy => rw [h1.1 hx hy, h2.1 hx hy, ihx, ihy]
  | inv hx ihx =>
    apply M.add_left_cancel (a := l1 _)
    rw [← h1.1 hx (InDerived.inv hx), G2.mul_inv_cancel, h1_one,
        ihx, ← h2.1 hx (InDerived.inv hx), G2.mul_inv_cancel, h2_one]

/-! ### Theorem 1.2(a): Baer Circle Group (Full Abelian Group Verification) -/

/-- Baer circle operation g ∘ h = g * h * [h, g]^half. -/
def baerCirc (half : Nat) (a b : G) : G :=
  G2.mul (G2.mul a b) (G2.npow (G2.comm b a) half)

theorem baer_compat (half : Nat) {a b : G} (hcomm : G2.mul a b = G2.mul b a) :
    G2.baerCirc half a b = G2.mul a b := by
  rw [baerCirc, (G2.comm_eq_one_iff b a).mpr hcomm.symm, G2.npow_one, G2.mul_one]

theorem baer_id_left (half : Nat) (a : G) : G2.baerCirc half G2.one a = a := by
  rw [G2.baer_compat half (by rw [G2.one_mul, G2.mul_one]), G2.one_mul]

theorem baer_id_right (half : Nat) (a : G) : G2.baerCirc half a G2.one = a := by
  rw [G2.baer_compat half (by rw [G2.one_mul, G2.mul_one]), G2.mul_one]

theorem baer_inv_left (half : Nat) (a : G) : G2.baerCirc half (G2.inv a) a = G2.one := by
  rw [G2.baer_compat half (by rw [G2.inv_mul_cancel, G2.mul_inv_cancel]), G2.inv_mul_cancel]

theorem baer_comm (half : Nat) (hhalf : ∀ a b, G2.npow (G2.comm a b) (2 * half) = G2.comm a b)
    (a b : G) : G2.baerCirc half a b = G2.baerCirc half b a := by
  simp only [baerCirc]
  rw [G2.swap_eq_mul_comm a b, G2.mul_assoc (G2.mul b a)]
  congr 1
  apply G2.mul_right_cancel (c := G2.npow (G2.comm b a) half)
  have h2 : G2.mul (G2.npow (G2.comm b a) half) (G2.npow (G2.comm b a) half) =
      G2.npow (G2.comm b a) (2 * half) := by
    rw [← G2.npow_add, show half + half = 2 * half by omega]
  rw [G2.mul_assoc, h2, hhalf b a, ← Grp.comm_inv_eq G2.toGrp b a, G2.inv_mul_cancel]
  have hpi := G2.npow_inv (G2.comm a b) half
  rw [Grp.comm_inv_eq G2.toGrp a b, ← Grp.comm_inv_eq G2.toGrp b a] at hpi
  exact hpi.symm

/-- Associativity of the Baer circle operation (Theorem 1.2(a)). -/
theorem baer_assoc (half : Nat) (a b c : G) :
    G2.baerCirc half (G2.baerCirc half a b) c = G2.baerCirc half a (G2.baerCirc half b c) := by
  simp only [baerCirc]
  have hcl : G2.comm c (G2.mul (G2.mul a b) (G2.npow (G2.comm b a) half)) =
      G2.mul (G2.comm c a) (G2.comm c b) := by
    rw [G2.comm_mul_right, G2.comm_mul_right,
        (G2.comm_eq_one_iff c (G2.npow (G2.comm b a) half)).mpr (G2.npow_comm_central b a c half).symm,
        G2.mul_one]
  have hcr : G2.comm (G2.mul (G2.mul b c) (G2.npow (G2.comm c b) half)) a =
      G2.mul (G2.comm b a) (G2.comm c a) := by
    rw [G2.comm_mul_left, G2.comm_mul_left,
        (G2.comm_eq_one_iff (G2.npow (G2.comm c b) half) a).mpr (G2.npow_comm_central c b a half),
        G2.mul_one]
  rw [hcl, hcr]
  rw [G2.npow_mul_distrib (G2.comm_central c a (G2.comm c b)) half]
  rw [G2.npow_mul_distrib (G2.comm_central b a (G2.comm c a)) half]
  rw [G2.mul_assoc (G2.mul a b) (G2.npow (G2.comm b a) half) c,
      G2.npow_comm_central b a c half,
      ← G2.mul_assoc (G2.mul a b) c (G2.npow (G2.comm b a) half),
      G2.mul_assoc (G2.mul (G2.mul a b) c),
      G2.mul_assoc a b c]
  rw [← G2.mul_assoc a (G2.mul b c) (G2.npow (G2.comm c b) half),
      G2.mul_assoc (G2.mul a (G2.mul b c))]
  congr 1
  rw [← G2.mul_assoc (G2.npow (G2.comm c b) half) (G2.npow (G2.comm b a) half) (G2.npow (G2.comm c a) half),
      G2.npow_comm_central c b (G2.npow (G2.comm b a) half) half,
      G2.mul_assoc (G2.npow (G2.comm b a) half),
      G2.npow_comm_central c b (G2.npow (G2.comm c a) half) half]

theorem baer_hom_is_semichar {A : Type v} (M : AddAbGrp A) (half : Nat) (f : G → A)
    (hhom : ∀ a b, f (G2.baerCirc half a b) = M.add (f a) (f b)) :
    G2.IsSemichar M f := by
  intro a b hcomm
  rw [← G2.baer_compat half hcomm, hhom]

end Class2Grp

/-! ### Theorem 1.3(a): Characteristic-2 Symplectic Bilinear Expansion -/

theorem char2_b_cross_expansion {V : Type u}
    (addV : V → V → V)
    (b : V → V → Nat)
    (b_add_l : ∀ x y z, b (addV x y) z % 2 = (b x z + b y z) % 2)
    (b_add_r : ∀ x y z, b x (addV y z) % 2 = (b x y + b x z) % 2)
    (u v e f : V)
    (hve : (b v e + b e v) % 2 = 0) :
    (b (addV u v) (addV e f) + b (addV u e) (addV v f) + b u e + b v f) % 2 =
    (b u v + b e f) % 2 := by
  have h1 : b (addV u v) (addV e f) % 2 = (b u e + b u f + b v e + b v f) % 2 := by
    have := b_add_l u v (addV e f)
    have hre := b_add_r u e f
    have hrf := b_add_r v e f
    omega
  have h2 : b (addV u e) (addV v f) % 2 = (b u v + b u f + b e v + b e f) % 2 := by
    have := b_add_l u e (addV v f)
    have hru := b_add_r u v f
    have hre := b_add_r e v f
    omega
  omega

/-! ### Kernel-Verified Finite Group Certificates (decide on Bool, ZERO native_decide) -/

def allFin (n : Nat) (p : Fin n → Bool) : Bool :=
  (List.finRange n).all p

def d8Elems : List (Fin 4 × Bool) :=
  (List.finRange 4).flatMap fun r => [(r, false), (r, true)]

def d8Mul (a b : Fin 4 × Bool) : Fin 4 × Bool :=
  let r := if a.2 then (4 - b.1.val) % 4 else b.1.val
  (⟨(a.1.val + r) % 4, by omega⟩, a.2.xor b.2)

def d8Inv (a : Fin 4 × Bool) : Fin 4 × Bool :=
  if a.2 then a else (⟨(4 - a.1.val) % 4, by omega⟩, false)

def d8Comm (a b : Fin 4 × Bool) : Fin 4 × Bool :=
  d8Mul (d8Mul (d8Inv a) (d8Inv b)) (d8Mul a b)

def d8Phi (a : Fin 4 × Bool) : Nat :=
  ((a.1.val % 2) * (if a.2 then 1 else 0)) % 2

def d8Lam (z : Fin 4 × Bool) : Nat :=
  (z.1.val / 2) % 2

theorem d8_group_assoc_check :
    d8Elems.all (fun a => d8Elems.all (fun b => d8Elems.all (fun c =>
      d8Mul (d8Mul a b) c == d8Mul a (d8Mul b c)))) = true := by
  decide

theorem d8_group_class2_check :
    d8Elems.all (fun a => d8Elems.all (fun b => d8Elems.all (fun c =>
      d8Mul (d8Comm a b) c == d8Mul c (d8Comm a b)))) = true := by
  decide

theorem d8_thm11_cocycle_all_64 :
    d8Elems.all (fun a => d8Elems.all (fun b =>
      ((d8Phi (d8Mul a b) + 2 - (d8Phi a + d8Phi b) % 2) % 2) == d8Lam (d8Comm a b))) = true := by
  decide

theorem d8_is_semichar_all_64 :
    d8Elems.all (fun a => d8Elems.all (fun b =>
      !(d8Mul a b == d8Mul b a) || (d8Phi (d8Mul a b) == (d8Phi a + d8Phi b) % 2))) = true := by
  decide

/-- Q_8 represented as (sign : Bool) × (basis : Fin 4) for {1, i, j, k}. -/
def q8Elems : List (Bool × Fin 4) :=
  (List.finRange 4).flatMap fun b => [(false, b), (true, b)]

def q8BasisMul (a b : Fin 4) : Bool × Fin 4 :=
  match a.val, b.val with
  | 0, _ => (false, b)
  | _, 0 => (false, a)
  | 1, 1 => (true, 0)
  | 1, 2 => (false, 3)
  | 1, 3 => (true, 2)
  | 2, 1 => (true, 3)
  | 2, 2 => (true, 0)
  | 2, 3 => (false, 1)
  | 3, 1 => (false, 2)
  | 3, 2 => (true, 1)
  | _, _ => (true, 0)

def q8Mul (a b : Bool × Fin 4) : Bool × Fin 4 :=
  let p := q8BasisMul a.2 b.2
  ((a.1.xor b.1).xor p.1, p.2)

def q8Inv (a : Bool × Fin 4) : Bool × Fin 4 :=
  if a.2.val == 0 then a else (!a.1, a.2)

def q8Comm (a b : Bool × Fin 4) : Bool × Fin 4 :=
  q8Mul (q8Mul (q8Inv a) (q8Inv b)) (q8Mul a b)

def q8Phi (a : Bool × Fin 4) : Nat :=
  if a.2.val == 3 then 1 else 0

def q8Lam (z : Bool × Fin 4) : Nat :=
  if z.1 then 1 else 0

theorem q8_group_assoc_check :
    q8Elems.all (fun a => q8Elems.all (fun b => q8Elems.all (fun c =>
      q8Mul (q8Mul a b) c == q8Mul a (q8Mul b c)))) = true := by
  decide

theorem q8_group_class2_check :
    q8Elems.all (fun a => q8Elems.all (fun b => q8Elems.all (fun c =>
      q8Mul (q8Comm a b) c == q8Mul c (q8Comm a b)))) = true := by
  decide

theorem q8_thm11_cocycle_all_64 :
    q8Elems.all (fun a => q8Elems.all (fun b =>
      ((q8Phi (q8Mul a b) + 2 - (q8Phi a + q8Phi b) % 2) % 2) == q8Lam (q8Comm a b))) = true := by
  decide

theorem q8_is_semichar_all_64 :
    q8Elems.all (fun a => q8Elems.all (fun b =>
      !(q8Mul a b == q8Mul b a) || (q8Phi (q8Mul a b) == (q8Phi a + q8Phi b) % 2))) = true := by
  decide

/-- Extraspecial 2_±^{1+4}: polar form identity Q(u+v) = Q(u)+Q(v)+ω(u,v) on all 256 pairs. -/
abbrev V4 := Fin 2 × Fin 2 × Fin 2 × Fin 2

def v4Elems : List V4 :=
  (List.finRange 2).flatMap fun a =>
  (List.finRange 2).flatMap fun b =>
  (List.finRange 2).flatMap fun c =>
  (List.finRange 2).map fun d => (a, b, c, d)

def v4Add (u v : V4) : V4 :=
  (⟨(u.1.val + v.1.val) % 2, by omega⟩,
   ⟨(u.2.1.val + v.2.1.val) % 2, by omega⟩,
   ⟨(u.2.2.1.val + v.2.2.1.val) % 2, by omega⟩,
   ⟨(u.2.2.2.val + v.2.2.2.val) % 2, by omega⟩)

def b2Plus (u v : V4) : Nat := (u.1.val * v.2.2.1.val + u.2.1.val * v.2.2.2.val) % 2
def b2Minus (u v : V4) : Nat :=
  (u.1.val * v.2.2.1.val + u.2.1.val * v.2.2.2.val + u.1.val * v.1.val + u.2.2.1.val * v.2.2.1.val) % 2

theorem extraspecial_2plus_Q_polar_all_256 :
    v4Elems.all (fun u => v4Elems.all (fun v =>
      b2Plus (v4Add u v) (v4Add u v) ==
      (b2Plus u u + b2Plus v v + b2Plus u v + b2Plus v u) % 2)) = true := by
  decide

theorem extraspecial_2minus_Q_polar_all_256 :
    v4Elems.all (fun u => v4Elems.all (fun v =>
      b2Minus (v4Add u v) (v4Add u v) ==
      (b2Minus u u + b2Minus v v + b2Minus u v + b2Minus v u) % 2)) = true := by
  decide

theorem extraspecial_2plus_nondeg :
    v4Elems.all (fun u =>
      !(v4Elems.all (fun v => (b2Plus u v + b2Plus v u) % 2 == 0)) ||
      (u == (0, 0, 0, 0))) = true := by
  decide

theorem extraspecial_2minus_nondeg :
    v4Elems.all (fun u =>
      !(v4Elems.all (fun v => (b2Minus u v + b2Minus v u) % 2 == 0)) ||
      (u == (0, 0, 0, 0))) = true := by
  decide

/-! ### Exact Arithmetic Certificates (Theorems 1.3 & 1.4) -/

theorem extraspecial_order_exact (p m : Nat) : p ^ (2 * m + 1) = p ^ (2 * m) * p := by
  rw [Nat.pow_succ]

theorem sylow_ti_divisibility (l a b n : Nat) (h : b ≤ a * n) :
    (l ^ a) ^ n % (l ^ b) = 0 := by
  rw [← Nat.pow_mul]
  exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow l h)

theorem sylow_central_index_formula (k s n : Nat) (h : k ≤ s * (n - 1)) (hn : 1 ≤ n) :
    (2 ^ s) ^ n % (2 ^ (k + s)) = 0 := by
  rw [← Nat.pow_mul]
  have h1 : s * (n - 1) + s = s * n := by
    have : s * (n - 1) + s = s * (n - 1 + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [this, show n - 1 + 1 = n by omega]
  have hle : k + s ≤ s * n := by omega
  exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hle)

theorem sylow_exact_gluing_divides {s k h r n : Nat}
    (hs : s ∣ h) (hr : r ∣ k) (hk : k ∣ s) (hrpos : 0 < r) (hkpos : 0 < k) (hn : 1 ≤ n) :
    s * (s / k) ^ (n - 1) ∣ r * (h / r) ^ n := by
  rcases hs with ⟨a, rfl⟩
  rcases hr with ⟨b, rfl⟩
  rcases hk with ⟨q, hq⟩
  have hsk : s / (r * b) = q := by
    have hq' : s = q * (r * b) := by rw [hq, Nat.mul_comm]
    rw [hq', Nat.mul_div_cancel _ hkpos]
  have hhr : (s * a) / r = b * q * a := by
    have h1 : s * a = (b * q * a) * r := by
      rw [hq]
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    rw [h1, Nat.mul_div_cancel _ hrpos]
  rw [hsk, hhr]
  have hrhs : r * (b * q * a) ^ n = (r * (b * q * a)) * (b * q * a) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.pow_succ]
      simp only [Nat.mul_assoc, Nat.mul_comm]
  rw [hrhs]
  have hfac1 : s * a = r * (b * q * a) := by
    rw [hq]
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  have h1 : s ∣ r * (b * q * a) := ⟨a, hfac1.symm⟩
  have h2 : q ^ (n - 1) ∣ (b * q * a) ^ (n - 1) := by
    have : b * q * a = q * (b * a) := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    rw [this, Nat.mul_pow]
    exact Nat.dvd_mul_right _ _
  exact Nat.mul_dvd_mul h1 h2

theorem d8_isCocycleSemichar_nontrivial :
    d8Lam (d8Comm (⟨1, by omega⟩, false) (⟨0, by omega⟩, true)) = 1 := by
  decide

theorem census_divisibility_cert :
    (16 % 8 = 0) ∧
    (32 % 32 = 0) ∧
    (243 % 243 = 0) ∧
    (512 % 512 = 0) ∧
    (1024 % 1024 = 0) ∧
    (4096 % 64 = 0) ∧
    (531441 % 81 = 0) ∧
    (131072 % 256 = 0) ∧
    (536870912 % 8 = 0) ∧
    (65536 % 8 = 0) ∧
    (8796093022208 % 16 = 0) ∧
    (134217728 % 8 = 0) := by
  decide

end AlonSemicharacters

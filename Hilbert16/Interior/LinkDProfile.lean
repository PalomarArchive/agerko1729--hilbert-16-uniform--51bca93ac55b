module

public import Hilbert16.Interior.LinkBoth
public import Hilbert16.Interior.LinkPairedLaw

@[expose] public section

/-! # Matching constant damping to the comparable-rate cluster equation -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Relax
variable {Q : Type} {n : ℕ} (B : Damped Q n)

def profile : Dual.Profile (Fin n) := ⟨univ,(0,1),B.layers.endAt,fun i => (B.layers.r i,0)⟩

def rateFloor (G : Unit B.layers) := G.s/4

theorem principal (G : Unit B.layers) {d : ℝ} (hd : 0 < d) :
    Dual.Principal (profile B) d (rateFloor B G) := by
  refine ⟨fun _ => by simpa [Dual.rate,profile] using hd,fun i => by
    simpa [Dual.rate,profile] using B.layers.positive i,fun i _ => ?_⟩
  have ht : (1:ℝ) ≤ G.k i := by exact_mod_cast G.positive i
  simp only [Dual.rate,profile,rateFloor,zero_mul,add_zero,G.rate]
  linarith [mul_le_mul_of_nonneg_right ht G.pos.le]

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

theorem coupled (hb : B.weighted = false) {x : Point Q n} (hL : L x ≠ 0) (t z : ℝ) :
    B.F (x.1,t,z) = Dual.field (profile B) B.f (keyMap x) (W x/L x) (L x) t z := by
  have hv : Dual.rates (profile B) (keyMap x).2.1 (W x/L x) (L x) t =
      B.layers.val x.1.2.1 (L x) t := by
    ext i; simp only [Dual.rates,Dual.rate,profile,zero_mul,add_zero,Profile.val]; rfl
  have hd (a) : Dual.drop (profile B) a = 0 := by ext; simp [Dual.drop,profile]
  rw [velocity B hb,Dual.field,hv,hd]
  simp only [force,profile,Dual.rate,zero_add,one_mul]
  change -W x*z + L x*(B.f (x.1.1,B.layers.val x.1.2.1 (L x) t,z) - B.f (x.1.1,0,z)) =
    L x*(B.f (x.1.1,B.layers.val x.1.2.1 (L x) t,z) - B.f (x.1.1,0,z) - W x/L x*z)
  field_simp
  ring

abbrev Joint (G : Unit B.layers) (p : Q) := Dual.Equation (coordinates Q) (profile B) B.f p (rateFloor B G)

theorem joint (G : Unit B.layers) {p : Q} (h : AnalyticAt ℝ B.f (p,0,0)) : Nonempty (Joint B G p) :=
  Dual.equation _ _ _ _ _ (div_pos G.pos (by norm_num)) h

theorem actual (hb : B.weighted = false) {x : Point Q n} (hL : L x ≠ 0) {ε : ℝ} (h : Good B ε x) :
    AnalyticAt ℝ (endpoint B.F) x ∧
      Dual.Actual ε (profile B) B.f (keyMap x) (W x/L x) (L x) (endpoint B.F x) := by
  refine ⟨analytic_endpoint h.1,solution B.F x,(solves h.1).1,rfl,fun t ht => ?_⟩
  rw [← coupled B hb hL]
  exact ⟨h.2 _ ht,((solves h.1).2 _ ht).1⟩

variable {m : ℕ} {z : ℕ → Fin m → ℝ} {C : Elimination.Flagged z}
    {q : (Fin m → ℝ) →L[ℝ] Point Q n} (T : Bridge.Clock C (L ∘ q ∘ C.back))
    (S : Bridge.Clock C (W ∘ q ∘ C.back)) {p : Q} {G : Unit B.layers} (H : Joint B G p)

theorem comparable (hb : B.weighted = false) (hr : S.r = T.r) {d : ℝ} (he : Hits C q p d) (hd : d < H.ε)
    (h : ∀ᶠ u in near C (Point Q n), Good B H.ε (arg C q u)) : Displaced C q (endpoint B.F) := by
  obtain ⟨K,hk⟩ := he.key
  refine H.paired K T S hr (principal B G (slope_pos T S)) (hk.trans_lt hd) ?_
  filter_upwards [h,(high C q L T).eventually_gt_atTop 0] with x hx hl
  exact actual B hb hl.ne' hx

end Hilbert16.Interior.Links.Relax


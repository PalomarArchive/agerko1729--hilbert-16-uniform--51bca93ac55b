module

public import Hilbert16.Transfer.Root.Mesh

@[expose] public section

/-! The actual analytic forcing on a common parameter ball. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Root
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}


open Alphabet Metric
open Flags.Generated (WordExpansion)
variable [Fintype I] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {p : Y} {f : Carrier Y I → ℂ} {G : Mesh I}

def deposit := 5000+200*Law.tax
lemma deposit_pos : 0 < deposit := by unfold deposit; linarith [Law.tax_one]
def share := 1/(320000*Law.tax)
lemma share_pos : 0 < share := by unfold share; have := Law.tax_one; positivity
lemma share_size : 3200*Law.tax*share = 1/100 := by
  have := Law.tax_one; unfold share; field_simp; ring
def small (G : Mesh I) := share*(1/8)*Real.exp (-deposit*(1+G.D))
omit [Fintype I] in
lemma small_pos (G : Mesh I) : 0 < small G := by unfold small; have := share_pos; positivity
omit [Fintype I] in
lemma small_le (G : Mesh I) : small G ≤ share*(1/8) := by
  unfold small
  have := share_pos
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr deposit_pos.le) (by positivity)))

structure Source (G : Mesh I) (p : Y) (f : Carrier Y I → ℂ) where
  T : WordExpansion p (Alphabet.lift f)
  D : Scaled univ T (deposit*G.cost) (small G)

theorem exists_source (G : Mesh I) (h : AnalyticAt ℂ f (p,0,0)) : Nonempty (Source G p f) := by
  obtain ⟨T⟩ := Alphabet.expansion h
  obtain ⟨D⟩ := exists_scaled (H:=univ) T (mul_nonneg deposit_pos.le (Nat.cast_nonneg G.cost)) (small_pos G)
  exact ⟨T,D⟩

namespace Source
variable (F : Source G p f) {y : Carrier Y I}

abbrev J := ball (origin (I:=I) p) F.D.b
lemma param (hy : y ∈ F.J) : y.1 ∈ ball p F.T.radius :=
  ball_subset_ball (F.D.inner.trans (min_le_right _ _)) ((carrier_ball y).mp hy).1

def budget : Budget G.law share deposit :=
  ⟨F.D.V,F.D.nonneg,F.D.sums,F.D.bound,share_pos,by
    rw [share,div_le_one (by linarith [Law.tax_one])]; linarith [Law.tax_one],deposit_pos.le⟩

lemma ready (hy : y ∈ F.J) : F.budget.Ready (terms F.T F.D.r y) y.2.2 := by
  constructor
  · have hu := (((carrier_ball y).mp hy).2.2.le.trans F.D.inner).trans (min_le_left _ _)
    rw [small,neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at hu
    exact hu
  intro i
  have hh : 1+(G.law.price i:ℝ) ≤ (G.cost:ℝ)*i.val.length := by exact_mod_cast G.price i
  refine le_trans ?_ ((F.D.fit _ hy i).trans (mul_le_mul_of_nonneg_right (small_le G) (F.D.nonneg i)))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh deposit_pos.le)) (norm_nonneg _)

def scene : Scene G.law F.J 1 share deposit where
  B := F.budget
  openJ := isOpen_ball
  d y := y.2.2
  g := terms F.T F.D.r
  dhol _ _ := analyticAt_snd.comp analyticAt_snd
  hol i _ hy := Alphabet.hol _ (F.param hy) i
  ready _ hy := F.ready hy
  room := by unfold deposit; linarith

abbrev site (σ : Bool) (y : Carrier Y I) (q Q : ℂ) := F.scene.site σ y q Q

theorem actual (hy : y ∈ F.J) (a : I → ℂ)
    (ha : a = fun i => y.2.1 i*G.wave q Q w i) (hx : ‖a‖ ≤ F.T.span) (hz : ‖(F.D.r:ℂ)*z‖ ≤ F.T.span) :
    (F.site σ y q Q).RHS w z = (f (y.1,a,(F.D.r:ℂ)*z)-f (y.1,0,(F.D.r:ℂ)*z))/(F.D.r:ℂ) := by
  let g := cells a ((F.D.r:ℂ)*z)
  have he : Cluster.Letters.erase (lives univ) g = cells 0 ((F.D.r:ℂ)*z) := by
    funext i
    cases i <;> simp [Cluster.Letters.erase,lives,cells,g]
  have ht := (Alphabet.sum (H:=univ) F.T y.1 (F.param hy) g (cells_le hx hz)).div_const (F.D.r:ℂ)
  rw [he] at ht
  refine (tsum_congr (fun i : Forced I => ?_)).trans ht.tsum_eq
  change terms F.T F.D.r y i * G.law.base q Q (G.sumPitch i.val) *
    power (G.law.shape (G.sumPitch i.val)).exp w * z^Mesh.order i.val = _
  unfold g; rw [ha,G.product]
  unfold Mesh.parts terms
  ring

end Source
end Hilbert16.Transfer.Sector.Root

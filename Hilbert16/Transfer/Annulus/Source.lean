module

public import Hilbert16.Transfer.Annulus.Assemble
public import Hilbert16.Transfer.Annulus.Mesh

@[expose] public section

/-! A common neighbourhood and state scale in the analytic
annular field. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

open Alphabet
variable {H : Set I}
open Metric
open Flags.Generated (WordExpansion)
variable [Fintype I] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {p : Y} {f : Carrier Y I → ℂ} {U : Mesh H}

namespace Law
variable {T : Type} (L : Law T)
def deposit := L.loss+100
lemma dpos : 0 < L.deposit := by unfold deposit; linarith [L.loss_pos]
def share := 1/(400*(1+L.priceK 0))
lemma spos : 0 < L.share := by unfold share; have := L.priceK_pos 0; positivity
lemma share_le : L.share ≤ 1 := by
  have := L.priceK_pos 0; rw [share,div_le_one (by positivity)]; linarith
lemma share_size : L.share*(2*L.priceK 0) ≤ 1/100 := by
  have := L.priceK_pos 0
  rw [share,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith
def small := L.share*(1/16)*Real.exp (-L.deposit*(1+L.G.D))
lemma small_pos : 0 < L.small := by unfold small; have := L.spos; positivity
lemma small_le : L.small ≤ L.share := by
  unfold small
  have := L.spos
  refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)).trans (by linarith)
  have := L.dpos; nlinarith [Nat.cast_nonneg (α:=ℝ) L.G.D]
end Law

structure Source (U : Mesh H) (p : Y) (f : Carrier Y I → ℂ) where
  T : WordExpansion p (Alphabet.lift f)
  D : Scaled H T (U.law.deposit*U.cost) U.law.small

theorem exists_source (U : Mesh H) (h : AnalyticAt ℂ f (p,0,0)) : Nonempty (Source U p f) := by
  obtain ⟨T⟩ := Alphabet.expansion h
  obtain ⟨D⟩ := exists_scaled (H:=H) T (mul_nonneg U.law.dpos.le (Nat.cast_nonneg U.cost)) U.law.small_pos
  exact ⟨T,D⟩

namespace Source
variable (F : Source U p f) {y : Carrier Y I}

abbrev J := ball (origin (I:=I) p) F.D.b
lemma param (hy : y ∈ F.J) : y.1 ∈ ball p F.T.radius :=
  ball_subset_ball (F.D.inner.trans (min_le_right _ _)) ((carrier_ball y).mp hy).1

def budget : Budget U.law U.law.share U.law.deposit :=
  ⟨F.D.V,F.D.nonneg,F.D.sums,F.D.bound,U.law.spos,U.law.share_le,U.law.dpos.le⟩

lemma ready (hy : y ∈ F.J) : F.budget.Ready (terms F.T F.D.r y) y.2.2 := by
  constructor
  · have hu := (((carrier_ball y).mp hy).2.2.le.trans F.D.inner).trans (min_le_left _ _)
    rw [Law.small,neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at hu
    exact hu
  intro i
  have hh : (U.law.cost i:ℝ) ≤ (U.cost:ℝ)*i.val.length := by exact_mod_cast U.price i
  refine le_trans ?_ ((F.D.fit _ hy i).trans (mul_le_mul_of_nonneg_right U.law.small_le (F.D.nonneg i)))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh U.law.dpos.le)) (norm_nonneg _)

def scene : Scene U.law F.J U.law.share U.law.deposit where
  B := F.budget
  openJ := isOpen_ball
  d y := y.2.2
  g := terms F.T F.D.r
  dhol _ _ := analyticAt_snd.comp analyticAt_snd
  hol i _ hy := Alphabet.hol _ (F.param hy) i
  ready _ hy := F.ready hy
  room := le_rfl

abbrev site (σ : Bool) (y : Carrier Y I) (q Q : ℂ) := F.scene.site σ y q Q

theorem actual (hy : y ∈ F.J) (a : I → ℂ)
    (ha : a = fun i => y.2.1 i*(F.site σ y q Q).tone (U.freq i) w) (hx : ‖a‖ ≤ F.T.span) (hz : ‖(F.D.r:ℂ)*z‖ ≤ F.T.span) :
    (F.site σ y q Q).RHS w z = (f (y.1,a,(F.D.r:ℂ)*z)-
      f (y.1,Cluster.Letters.erase H a,(F.D.r:ℂ)*z))/(F.D.r:ℂ) := by
  let g := cells a ((F.D.r:ℂ)*z)
  have he : Cluster.Letters.erase (lives H) g = cells (Cluster.Letters.erase H a) ((F.D.r:ℂ)*z) := by
    funext i
    cases i with
    | none => simp [Cluster.Letters.erase,lives,cells,g]
    | some i =>
      have hh : some i ∈ lives H ↔ i ∈ H := by simp [lives,mem_image]
      by_cases hi : i ∈ H
      · exact (ite_eq_left (hh.mpr hi)).trans (ite_eq_left hi).symm
      exact (ite_eq_right (mt hh.mp hi)).trans (ite_eq_right hi).symm
  have ht := (Alphabet.sum (H:=H) F.T y.1 (F.param hy) g (cells_le hx hz)).div_const (F.D.r:ℂ)
  rw [he] at ht
  refine (tsum_congr (fun i : Word H => ?_)).trans ht.tsum_eq
  change terms F.T F.D.r y i * (F.site σ y q Q).tone (U.total i.val) w * z^Mesh.order i.val = _
  unfold g; rw [ha,U.product]
  unfold terms
  ring

end Source
end Hilbert16.Transfer.Sector.Annulus

module

public import Hilbert16.Flags.ResponseLower
public import Hilbert16.Flags.ResponseAffine
public import Hilbert16.Flags.TrialField

@[expose] public section

/-! On an affine trial the only growth checks below the
parent concern scale values. Balance transports them to jets. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}

open Layout Transfer
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
    (bg : Fin (n+1) → Y → ℂ) (i : Fin (n+1)) (P : Probe (Point n Y))
    (F : Point n Y → ℂ) (H : RowFormula n Y)

omit [NormedSpace ℝ Y] in
lemma analytic_lower (w : Point n Y) : AnalyticAt ℂ (lowerPoint i) w := by
  refine (AnalyticAt.pi (fun j => ?_)).prod analyticAt_snd
  by_cases hj : j ≤ i
  · simp only [ite_eq_left hj]
    exact ((ContinuousLinearMap.proj j : (Fin (n+1) → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_fst
  simp only [ite_eq_right hj]; exact analyticAt_const

variable [IsScalarTower ℝ ℂ Y] {K : Set Y}

theorem Sampling.trial (q : P.I → Point n Y) (v : Y) (he : P.sample = fun w => L.trialPoint bg v (q w))
    (hc : IsCompact K) (ha : ∀ j,L.dep j → AnalyticOnNhd ℂ (bg j) K)
    (ho : ∀ᶠ w in P.l,(P.point w).2 ∈ K)
    (hb : ∀ j ≤ i, Rate P.l (Complex.re ∘ P.z) 0 (fun w => (P.point w).1 j)) :
    Sampling L bg i P := by
  have hp (w : P.I) (t : ℂ) : P.sample w t = L.rebuild bg (q w + t • (0,v)) := by rw [he]; rfl
  have hv (w : P.I) (t : ℂ) : ordinary P w t = (q w).2+t • v := by rw [ordinary,hp]; rfl
  have hf (j : Fin (n+1)) (hj : ¬ L.dep j) (w : P.I) (t : ℂ) : slot P j w t = (q w).1 j := by
    simp [slot,hp,rebuild,L.regenerated_free bg hj]
  have hs : Slots L bg i P := by
    refine ⟨fun j hj N => Orders.compact P.large hc (fun t ht => (ha j hj t ht).restrictScalars) ho,
      .of_forall fun j => .of_forall fun t => by rw [hp]; exact L.rebuild_balanced bg _,hb,?_,?_⟩
    · intro j hj hn N
      refine (Orders.const (x := P.anchor) (hb j hj)).congr (.of_forall fun w => .of_forall fun t => ?_)
      exact (hf j hn w (P.anchor w)).trans (hf j hn w t).symm
    intro N
    let A := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ
    have ht : Rate P.l (Complex.re ∘ P.z) 0 (fun w => (q w).2 + A (P.anchor w)) := by
      obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (continuousOn_id : ContinuousOn id K)
      refine Rate.bounded P.large (B := B) (ho.mono fun w hw => ?_)
      change ‖(q w).2 + P.anchor w • v‖ ≤ B
      rw [← hv]; exact hB _ hw
    exact (Orders.affine P.large A ht).congr (.of_forall fun w => .of_forall fun t => (hv w t).symm)
  refine hs.sampling ?_
  filter_upwards [ho] with w hw
  have hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (q w + P.anchor w • ((0,v):Point n Y)).2 := by
    change ordinary P w (P.anchor w) ∈ K at hw
    rw [hv] at hw
    exact fun j hj => ha j hj _ hw
  have hh : AnalyticAt ℂ (P.sample w) (P.anchor w) := by
    rw [funext (hp w)]
    exact (L.rebuild_analytic bg hg).comp_of_eq (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) rfl
  exact (analytic_lower i _).comp hh


end Hilbert16.Flags.Response

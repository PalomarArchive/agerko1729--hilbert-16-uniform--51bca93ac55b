module

public import Hilbert16.Transfer.Freeze.Affine
public import Hilbert16.Transfer.Comparable.Clock

@[expose] public section

/-! Thin perturbations of a clock whose leading variable belongs
to the active coordinates. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout.View.Clock
open Transfer
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {i s r : Fin (n+1)} {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {V : L.View bg J r} (D : V.Clock)

def vector (s : Fin (n+1)) (ρ : ℝ) (j : Fin (n+1)) := if j = s then ρ else if j < s then D.c j else 0

lemma vector_le {ρ : ℝ} {j : Fin (n+1)} (h : D.vector s ρ j ≠ 0) : j ≤ s := by
  by_contra! hn
  simp [vector,hn.ne',hn.not_gt] at h

lemma high_eq_affine (s) (ρ) : D.high s ρ = affineValue (D.vector s ρ) D.a := by
  funext z
  let c := D.vector s ρ
  have he : ∑ j,(c j:ℂ)*z.1 j = ∑ j ∈ insert s (Finset.Iio s),(c j:ℂ)*z.1 j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    simp only [Finset.mem_insert,Finset.mem_Iio,not_or] at hj
    simp [c,vector,hj.1,hj.2]
  have hh : ∑ j ∈ Finset.Iio s,(c j:ℂ)*z.1 j = ∑ j ∈ Finset.Iio s,(D.c j:ℂ)*z.1 j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have ht := Finset.mem_Iio.mp hj
    simp [c,vector,ht,ht.ne]
  change _ = (∑ j,(c j:ℂ)*z.1 j)+_
  rw [he,Finset.sum_insert (by simp),hh,show c s = ρ by simp [c,vector],add_assoc]
  rfl

lemma high_lowerPoint (hi : s ≤ i) (ρ : ℝ) (z : Point n Y) :
    D.high s ρ (lowerPoint i z) = D.high s ρ z := by
  rw [D.high_eq_affine,affine_lower (fun _ h => (D.vector_le h).trans hi)]

lemma high_analytic {z : Point n Y} (hz : z.2 ∈ J) (s) (ρ) : AnalyticAt ℂ (D.high s ρ) z := by
  rw [D.high_eq_affine]
  exact affine_analytic (D.analytic _ hz)

variable [m.NeBot] (h : T.Inputs bg J K ord) (hi : s ≤ i) (ρ e : ℝ)
include h hi

lemma high_change : Change (T.halo ord i e) (fun v => T.re i v.1)
    (fun v => D.high s ρ v.2) (fun v => T.eval ord (D.high s ρ) v.1) := by
  rw [D.high_eq_affine]
  exact h.affine_change i e (fun _ h => (D.vector_le h).trans hi) D.analytic

lemma high_gap : Tendsto (fun v => D.high s ρ v.2 - T.eval ord (D.high s ρ) v.1)
    (T.halo ord i e) (𝓝 0) :=
  (D.high_change h hi ρ e).gap (T.halo_large ord i e)

lemma high_halo : ∀ᶠ v in T.halo ord i e,AnalyticAt ℂ (D.high s ρ) v.2 ∧
    ‖D.high s ρ v.2 - T.eval ord (D.high s ρ) v.1‖ ≤ 1 := by
  obtain ⟨_,ha⟩ := h.halo_ord_bound i e D.analytic
  filter_upwards [ha,(D.high_gap h hi ρ e).norm.eventually_le_const (by simp : ‖(0:ℂ)‖<1)] with v ha hg
  refine ⟨?_,hg⟩
  rw [D.high_eq_affine]
  exact affine_analytic ha.1

end Hilbert16.Flags.Layout.View.Clock

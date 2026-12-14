module

public import Hilbert16.Flags.CertifiedProduct

@[expose] public section

/-! The Wirtinger chain rule for analytic operations on raw band functions. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.CauchyGreen
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem eval_complex (L : (I → ℂ) →L[ℂ] ℂ) (v : I → ℂ) :
    L v = ∑ i, L (Pi.single i 1) * v i := by
  nth_rw 1 [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show Pi.single i (v i) = v i • (Pi.single i 1 : I → ℂ) by simp [← Pi.single_smul]]
  rw [map_smul,smul_eq_mul,mul_comm]

theorem dbar_compose {G : I → ℂ → ℂ} {F : (I → ℂ) → ℂ} {z : ℂ}
    (hg : ∀ i, DifferentiableAt ℝ (G i) z) (hf : DifferentiableAt ℂ F (fun i => G i z)) :
    dbar (fun w => F (fun i => G i w)) z =
      ∑ i, fderiv ℂ F (fun j => G j z) (Pi.single i 1) * dbar (G i) z := by
  let L := fderiv ℂ F (fun j => G j z)
  have he (u) : fderiv ℝ (fun w => F (fun i => G i w)) z u = L (fun i => fderiv ℝ (G i) z u) := by
    have hd := (hf.hasFDerivAt.restrictScalars ℝ).comp z
      (hasFDerivAt_pi.mpr fun i => (hg i).hasFDerivAt)
    exact congrArg (fun a => a u) hd.fderiv
  simp only [dbar,he]
  rw [eval_complex L,eval_complex L,Finset.mul_sum,← Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  unfold L
  ring

end Hilbert16.CauchyGreen

namespace Hilbert16.Flags.Layout.Moving
open CauchyGreen
variable {α β : Type*} {l : Filter α} {m : Filter β} [m.NeBot] {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {k : ℕ} {O : β → Set ℂ} {i : Fin (n+1)}

lemma Costs.sum {I : Type*} (s : Finset I) {G : I → β × ℂ → ℂ}
    (h : ∀ j ∈ s, T.Costs i k O (G j)) : T.Costs i k O (∑ j ∈ s, G j) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact .zero .rfl
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem PoleRegular.compose {I : Type} [Fintype I] {G : I → β × ℂ → ℂ}
    (hg : ∀ j, T.PoleRegular i k O (G j)) {K : Set (I → ℂ)} (hK : IsCompact K)
    (hv : ∀ᶠ x in T.points k O, (fun j => G j x) ∈ K) {F : (I → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ F K) : T.Regular i k O (fun x => F (fun j => G j x)) := by
  classical
  let v := fun x j => G j x
  have hs := eventually_all.mpr fun j => (hg j).smooth
  have hb (H : (I → ℂ) → ℂ) (hH : AnalyticOnNhd ℂ H K) : T.Growth i k O (H ∘ v) := by
    have ht : ContinuousOn (fun x => ‖H x‖) K :=
      fun _ h => (hH _ h).continuousAt.norm.continuousWithinAt
    obtain ⟨C,hC⟩ := (hK.image_of_continuousOn ht).bddAbove
    exact Growth.bounded (hv.mono fun _ h => hC (mem_image_of_mem _ h))
  let P := fun j y => fderiv ℂ F y (Pi.single j 1)
  have hp (j) : AnalyticOnNhd ℂ (P j) K := fun _ h =>
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1 : I → ℂ)).analyticAt _).comp (hf _ h).fderiv
  refine ⟨?_,hb F hf,(Costs.sum Finset.univ fun j _ => (hg j).costs.mul (hb _ (hp j))).congr ?_⟩
  · filter_upwards [hs,hv] with x hs hv
    exact ((hf _ hv).restrictScalars (𝕜 := ℝ)).contDiffAt.comp _ (contDiffAt_pi.mpr hs)
  filter_upwards [hs,hv] with x hs hv
  rw [Finset.sum_apply]
  exact (dbar_compose (fun j => (hs j).differentiableAt one_ne_zero) (hf _ hv).differentiableAt).symm

theorem Regular.compose {I : Type} [Fintype I] {G : I → β × ℂ → ℂ}
    (hg : ∀ j, T.Regular i k O (G j)) {K : Set (I → ℂ)} (hK : IsCompact K)
    (hv : ∀ᶠ x in T.points k O, (fun j => G j x) ∈ K) {F : (I → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ F K) : T.Regular i k O (fun x => F (fun j => G j x)) := by
  exact PoleRegular.compose (fun j => (hg j).pole) hK hv hf

end Hilbert16.Flags.Layout.Moving

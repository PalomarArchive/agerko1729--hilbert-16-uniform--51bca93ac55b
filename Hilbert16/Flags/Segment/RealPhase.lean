module

public import Hilbert16.Flags.Segment.Tracks

@[expose] public section

/-! A perturbation of the ordinary input of high order
in the imaginary height leaves every real scale unchanged. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
local notation "ℛ" => T.points 0 (T.zone i)

variable {g : β × ℂ → Point n (ι→ℂ)}

lemma MasterTrial.center (h : T.MasterTrial y bg i g) :
    Tendsto (Prod.snd ∘ g) ℛ (𝓝 (lift y)) := by
  obtain ⟨P,X,_,_,⟨_,_,_,_,hq,hr⟩,_,hx⟩ := h
  exact (hr.target_limit.congr' hq.target).congr' (hx.fun_comp Prod.snd)

theorem MasterTrial.real (h : T.MasterTrial y bg i g) :
    ∀ᶠ x in ℛ,x.2.im = 0 → ∀ j,coord j (g x) = T.Z j x := by
  obtain ⟨P,X,hp,_,_,⟨k,_,hh⟩,hx⟩ := h
  have he : ∀ᶠ x in ℛ,∀ j,L.dep j → (P.place x).im = 0 →
      X.background x j (P.place x) = P.background x j (P.place x) := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : L.dep j
    · obtain ⟨C,hC⟩ := (hh.bound j hj).bound
      filter_upwards [hC] with x hC _ hu
      rw [hh.place,hu,abs_zero,zero_pow (by omega),norm_zero,mul_zero] at hC
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hC)
    exact .of_forall fun _ h => (hj h).elim
  filter_upwards [he,hx,hp] with x he hx hp hv j
  rw [←hx]
  change Complex.exp (L.path (X.anchor x) (X.background x) j (X.place x)) = _
  rw [hh.anchor,hh.place,L.path_eq_at (fun j hj => he j hj (hp.2.2.symm ▸ hv)),hp.1,hp.2.1,hp.2.2]
  rfl

theorem MasterTrial.ray (h : T.MasterTrial y bg i g) :
    ∀ᶠ x in m,∀ᶠ u : ℝ in atTop,∀ j,coord j (g (x,u)) = (T.D x).Z j u := by
  filter_upwards [T.every.mp h.real] with x hx
  filter_upwards [eventually_ge_atTop (T.stage 0 x)] with u hu
  exact hx (u:ℂ) ((T.D x).ray_zone i ((T.back 0 x).le.trans hu)) hu rfl

end Hilbert16.Flags.Layout.Moving


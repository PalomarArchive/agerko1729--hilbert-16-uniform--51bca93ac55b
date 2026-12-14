module

public import Hilbert16.Flags.MaskLive
public import Hilbert16.Flags.LayerDamping

@[expose] public section

/-! The derivatives of the antiholomorphic part are cutoff
errors, since the corresponding frozen expression is holomorphic. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Response
open Implicit Layout Transfer Complex CauchyGreen
variable {κ : Type} {l : Filter κ} {M : Masks l} {t : κ → ℂ} {F G : κ → ℂ → ℂ}

def barColumn : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (2:ℂ)⁻¹ • (ContinuousLinearMap.apply ℝ ℂ (1:ℂ) + Complex.I • ContinuousLinearMap.apply ℝ ℂ Complex.I)

lemma barColumn_eq (f : ℂ → ℂ) (z : ℂ) : barColumn (fderiv ℝ f z) = dbar f z := by
  change (2:ℂ)⁻¹ * (_+_) = _
  rw [dbar,div_eq_mul_inv,mul_comm];rfl

theorem Masks.Formula.bar (h : M.Formula t F G) (N : ℕ) : M.Pair N t (dbar ∘ F) 0 := by
  apply ((h.pair (N+1)).deriv.linear barColumn).cong
  · exact .of_forall fun i => .of_forall fun z => barColumn_eq _ _
  filter_upwards [h.hol] with x hx
  filter_upwards [hx.eventually_analyticAt] with z hz
  exact (barColumn_eq _ _).trans (dbar_eq_zero hz.differentiableAt)

theorem Masks.Live.defect (h : M.Live t F) (N : ℕ) :
    ∃ r > 0,∀ᶠ a in l,M.Damped a r (defectSize N (F a) (t a)) := by
  obtain ⟨_,_,r,hr,h⟩ := M.pair_iff.mp (h.choose_spec.bar N)
  rw [sub_zero] at h
  exact ⟨r,hr,h⟩

variable {α ι : Type} [Fintype ι] {m : Filter α} {f : Frame α} {n : ℕ}
    {L : Layout f m n} {i : Fin (n+1)} {z : κ → Point n (ι → ℂ)} {H : Site L i z t l}
    {g : κ → ℂ → ι → ℂ}

theorem Masks.Live.component (h : M.Live t g) (j : ι) : M.Live t (fun x s => g x s j) := by
  let T : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have ht : ExpBound l M.V (T ∘ Reexpansion.read g t) :=
    h.bound.of_le (.of_forall fun x => norm_le_pi_norm (g x (t x)) j)
  exact (Masks.Live.linear T ht).comp h

theorem Site.defects (H : Site L i z t l) (h : H.masks.Live t g) (j : ι) (N : ℕ) :
    ∃ r > 0,∀ᶠ a in l,L.JetDamped i (z a) r (defectSize N (fun s => g a s j) (t a)) := by
  obtain ⟨r,hr,h⟩ := (h.component j).defect N
  exact ⟨r,hr,h.mono fun _ hx => (H.damped ..).mp hx⟩

end Hilbert16.Flags.Response




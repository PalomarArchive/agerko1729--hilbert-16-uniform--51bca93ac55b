module

public import Hilbert16.Flags.CoreLeaf
public import Hilbert16.Flags.StrongCharacter

@[expose] public section

/-! Recovery of a cleared coefficient, uniform on the real-centered
complex core, even when the ordinary data vary on a compact set. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {ord : β × ℂ → Y} {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
  {D : Tree n Y (n+1)} {e : Exponent (n+1)} {d : ℕ}

lemma Moving.factors_inverse (e : Exponent (n+1)) (x : β × ℂ) :
    T.factors (Moving.coefficients e) (Fin.last n) x = (powerFn e (T.point ord x))⁻¹ := by
  have he : Finset.Iic (Fin.last n) = Finset.univ := by ext j; simp [Fin.le_last]
  rw [factors,he]
  change (∏ i : Fin (n+1), Complex.exp ((ofLex e i.rev:ℂ)*T.Z i x)) =
    (Complex.exp (-∑ i : Fin (n+1), (ofLex e i:ℂ) * T.Z i.rev x))⁻¹
  rw [Complex.exp_neg,inv_inv,Complex.exp_sum]
  have h := Equiv.prod_comp Fin.revPerm (fun j : Fin (n+1) => Complex.exp ((ofLex e j:ℂ)*T.Z j.rev x))
  change (∏ i : Fin (n+1), Complex.exp ((ofLex e i.rev:ℂ)*T.Z i.rev.rev x)) = _ at h
  simpa only [Fin.rev_rev] using h

def residualValue (D : Tree n Y (n+1)) (e : Exponent (n+1)) (x : Point n Y) :=
  D.root x / powerFn e x - D.array e.toList x.2

lemma residual_eq (D : Tree n Y (n+1)) (e : Exponent (n+1)) (x : Point n Y) :
    residualValue D e x = (powerFn e x)⁻¹ * (D.eraseAt le_rfl e).root x := by
  have hn : powerFn e x ≠ 0 := Complex.exp_ne_zero _
  rw [Tree.eraseAt,Tree.plus_root,Tree.atom_root]
  change D.root x / powerFn e x - D.array e.toList x.2 =
    (powerFn e x)⁻¹ * (D.root x + powerFn e x * -(D.array e.toList x.2))
  rw [mul_add,inv_mul_cancel_left₀ hn,div_eq_inv_mul,sub_eq_add_neg]

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]

lemma Certified.eraseAt (h : L.Certified bg J D le_rfl) (e : Exponent (n+1)) :
    L.Certified bg J (D.eraseAt le_rfl e) le_rfl :=
  h.plus (certified_atom _ _ (fun _ hx => (h.legal.analytic_array _ _ hx).neg))

theorem FitsAll.core_zero {T : L.Moving m A B U p} [m.NeBot] (hf : L.FitsAll A bg J D le_rfl) (hl : D.Legal J)
    (hi : T.Inputs bg J K ord) (he : Tree.First J D e 0 d) :
    Tendsto (T.eval ord (fun x => (powerFn e x)⁻¹ * D.root x)) (T.points d (T.core (Fin.last n) 1)) (𝓝 0) := by
  let R := T.bands ord J D
  have hr : T.Passable R (Fin.last n) 0 [] (Moving.raw R []) := by
    refine ⟨by simp,Eventually.of_forall fun _ => trivial,?_,Eventually.of_forall fun _ _ _ _ => rfl⟩
    rw [(T.match_bands D J ord).root]
    exact (hf T hi).regular
  have hh : ∀ σ, T.Lateral ((0 : Y → ℂ) ∘ ord) σ 0 :=
    fun _ => Eventually.of_forall fun _ => tendsto_const_nhds
  have ht := ((hf T hi).leaf_uniform hl hi.subset hi.band hh he).normalized (hf.expands hl hi) hr
  rw [zero_add,(T.match_bands D J ord).root] at ht
  refine ht.2.congr' (.of_forall fun x => ?_)
  rw [Pi.mul_apply,Moving.factors_inverse (ord := ord)]
  rfl

theorem Certified.recovery (h : L.Certified bg J D le_rfl) (hv : D.Cleared J e) :
    ∃ d, ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
      Tendsto (T.eval ord (residualValue D e)) (T.points d (T.core (Fin.last n) 1)) (𝓝 0) := by
  obtain ⟨d,hd⟩ := hv.erased_first le_rfl
  have hc := h.eraseAt e
  refine ⟨d,?_⟩
  filter_upwards [hc.fits] with A hf β m _ B U p T ord K hi
  exact (hf.core_zero hc.legal hi hd).congr' (Eventually.of_forall fun x => (residual_eq D e _).symm)

end Hilbert16.Flags.Layout

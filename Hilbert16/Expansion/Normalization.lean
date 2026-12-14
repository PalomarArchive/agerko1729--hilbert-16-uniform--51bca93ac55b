module

public import Hilbert16.Expansion.Decay

@[expose] public section

/-!
# Changing normalization on a junction collar (§6.25)

The coefficient can vary with the target. Convergence and boundedness
are relative to a filter of receding targets. Boundedness of the two
functions being interpolated is deduced from that of the glued one.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Expansion

variable {X : Type*} {l : Filter X} {V : X → ℝ} {f g c E u χ W : X → ℂ}

theorem Decays.tendsto (h : Decays l V f) (hv : Tendsto V l atTop) :
    Tendsto f l (𝓝 0) := by
  obtain ⟨d,hd,h⟩ := h
  refine squeeze_zero_norm' (h.absorb hv (half_lt_self hd)) ?_
  exact Real.tendsto_exp_atBot.comp (hv.const_mul_atTop_of_neg (by linarith))

def Bounded (l : Filter X) (f : X → ℂ) : Prop := ∃ B : ℝ, ∀ᶠ x in l, ‖f x‖ ≤ B

def Approaches (l : Filter X) (f c : X → ℂ) : Prop :=
  Tendsto (fun x => f x - c x) l (𝓝 0)

theorem Approaches.bounded (h : Approaches l f c) (hb : Bounded l c) : Bounded l f := by
  obtain ⟨B,hB⟩ := hb
  refine ⟨B+1,?_⟩
  filter_upwards [hB,(Metric.tendsto_nhds.mp h) 1 one_pos] with x hx he
  rw [dist_zero_right] at he
  linarith [norm_sub_norm_le (f x) (c x)]

theorem Approaches.trans (h : Approaches l f g) (h' : Approaches l g c) :
    Approaches l f c := by
  unfold Approaches at *
  simpa only [sub_add_sub_cancel,add_zero] using h.add h'

theorem Bounded.mul_small (hb : Bounded l f) (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun x => g x * f x) l (𝓝 0) :=
  hg.zero_mul_isBoundedUnder_le hb

theorem perturb (he : ∀ᶠ x in l, g x = u x * f x + E x)
    (hu : Tendsto u l (𝓝 1)) (hE : Tendsto E l (𝓝 0)) (hb : Bounded l f) :
    Approaches l g f := by
  have h : Tendsto (fun x => u x - 1) l (𝓝 0) := by simpa using hu.sub_const 1
  have h₁ : Tendsto (fun x => (u x - 1) * f x + E x) l (𝓝 0) := by
    simpa using (hb.mul_small h).add hE
  exact h₁.congr' (he.mono fun x hx => by dsimp; rw [hx]; ring)

theorem unperturb (he : ∀ᶠ x in l, g x = u x * f x + E x)
    (hu : Tendsto u l (𝓝 1)) (hE : Tendsto E l (𝓝 0)) (hb : Bounded l g) :
    Approaches l f g := by
  have h : Tendsto (fun x => (u x)⁻¹) l (𝓝 1) := by simpa using hu.inv₀ one_ne_zero
  have h' : Tendsto (fun x => -(u x)⁻¹ * E x) l (𝓝 0) := by simpa using h.neg.mul hE
  refine perturb ?_ h h' hb
  filter_upwards [he,hu.eventually_ne one_ne_zero] with x hx hn
  rw [hx]
  field_simp
  ring

/-- The isolated error with all later multipliers restored. -/
theorem change_background {F G Z Z' : X → ℂ} (h : Decays l V (F-G))
    (hV : Tendsto V l atTop) (hZ : Subexponential l V (fun x => Complex.exp (Z x)))
    (he : Approaches l Z Z') :
    ∃ (u E : X → ℂ), Tendsto u l (𝓝 1) ∧ Tendsto E l (𝓝 0) ∧
      ∀ x, F x * Complex.exp (Z x) = u x * (G x * Complex.exp (Z' x)) + E x := by
  let u := fun x => Complex.exp (Z x - Z' x)
  let e := fun x => (F x-G x) * Complex.exp (Z x)
  have hu : Tendsto u l (𝓝 1) := by simpa only [Complex.exp_zero] using he.cexp
  refine ⟨u,e,hu,(h.mul_subexponential hZ).tendsto hV,fun x => ?_⟩
  have he' : u x * Complex.exp (Z' x) = Complex.exp (Z x) := by
    unfold u
    rw [← Complex.exp_add,sub_add_cancel]
  rw [mul_left_comm (u x),he']
  unfold e
  ring

/-- The cutoff need only be bounded. The interpolated function
controls both unglued expressions. -/
theorem junction_limits (he : ∀ᶠ x in l, g x = u x * f x + E x)
    (hu : Tendsto u l (𝓝 1)) (hE : Tendsto E l (𝓝 0))
    (hw : ∀ᶠ x in l, W x = χ x * g x + (1-χ x) * f x)
    (hχ : Bounded l χ) (hc : Bounded l c) (hW : Approaches l W c) :
    Approaches l f c ∧ Approaches l g c := by
  have h₁ : Tendsto (fun x => u x - 1) l (𝓝 0) := by simpa using hu.sub_const 1
  have h₂ : Tendsto (fun x => 1 + (u x - 1) * χ x) l (𝓝 1) := by
    simpa using (hχ.mul_small h₁).const_add 1
  have h₃ : ∀ᶠ x in l, W x = (1 + (u x - 1) * χ x) * f x + E x * χ x := by
    filter_upwards [he,hw] with x hx hw
    rw [hw,hx]
    ring
  have hf := (unperturb h₃ h₂ (hχ.mul_small hE) (hW.bounded hc)).trans hW
  exact ⟨hf,(perturb he hu hE (hf.bounded hc)).trans hf⟩

end Hilbert16.Expansion

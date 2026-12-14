module

public import Hilbert16.Gluing.Defect
public import Hilbert16.Gluing.Interpolation
public import Hilbert16.Gluing.Isolation

@[expose] public section

/-!
# Defects of one junction

The three inherited lists account for the inner realization, the
glued exponent and the outer realization. The fourth defect is
supported where the cutoff varies. Its cost is the isolation scale.
-/

noncomputable section
open Filter Set Topology
namespace Hilbert16.Gluing
open CauchyGreen Expansion

variable {X : Type*} {l : Filter X} {D E : Terms X} {f g : X → ℂ}

theorem Grows.restrict (h : Grows l D) (hi : E ⊆ D) (s : Set X) :
    Grows (l ⊓ 𝓟 s) E :=
  fun T ht => (h T (hi ht)).mono_left (inf_le_inf_right _ inf_le_left)

theorem Control.extend {s : Set X} (hf : Control (l ⊓ 𝓟 s) D f)
    (hz : ∀ᶠ x in l, x ∉ s → f x = 0) : Control l D f := by
  obtain ⟨c,hc,hf⟩ := hf
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_inf_principal.mp hf,hz] with x hx hz
  by_cases hi : x ∈ s
  · exact hx hi
  rw [hz hi,norm_zero]
  exact envelope_nonneg _ _ _

theorem Control.zero (h : f =ᶠ[l] 0) : Control l D f :=
  ⟨1,one_pos,h.mono fun x hx => by
    rw [hx,Pi.zero_apply,norm_zero]
    exact envelope_nonneg _ _ _⟩

/-- The cofactor and the input are only estimated in the active region. -/
def Multiplies (l : Filter X) (D : Terms X) (s : Set X) (g f : X → ℂ) : Prop :=
  ∃ E ⊆ D, Control (l ⊓ 𝓟 s) E f ∧ Cofactor (l ⊓ 𝓟 s) E g

theorem Multiplies.control {s : Set X} (h : Multiplies l D s g f) (hd : Grows l D)
    (hz : ∀ x ∉ s, g x = 0) : Control l D (g*f) := by
  obtain ⟨E,he,hf,hg⟩ := h
  apply Control.mono _ he
  exact (hf.mul hg (hd.restrict he s)).extend
    (Eventually.of_forall fun x hx => by simp [hz x hx])

theorem Multiplies.of_zero {s : Set X} (hz : f =ᶠ[l ⊓ 𝓟 s] 0) :
    Multiplies l D s g f :=
  ⟨∅, Finset.empty_subset _, Control.zero hz, by simp [Cofactor]⟩

/-- The induction step of Proposition 5.25(i). Here Z is the glued
exponent and W is the exponent from the incoming band. -/
theorem control_glue {l : Filter ℂ} {D : Terms ℂ} {χ Z W G S : ℂ → ℂ}
    {T : Term ℂ} (ht : T ∈ D) (hd : Grows l D)
    (h : ∀ᶠ z in l, JunctionAt χ Z G S z)
    (hg : Multiplies l D {z | χ z ≠ 0} (fun z => χ z * Complex.exp (Z z)) (dbar G))
    (hz : Multiplies l D {z | χ z ≠ 0} (fun z => χ z * Complex.exp (Z z) * G z) (dbar Z))
    (hs : Multiplies l D {z | χ z ≠ 1} (fun z => 1-χ z) (dbar S))
    (hχ : ∀ᶠ z in l, z ∉ T.support → dbar χ z = 0)
    (hcut : Subexponential (l ⊓ 𝓟 T.support) T.cost (dbar χ))
    (hout : Subexponential (l ⊓ 𝓟 T.support) T.cost S)
    (hexp : Decays (l ⊓ 𝓟 T.support) T.cost (Z-W))
    (hiso : Decays (l ⊓ 𝓟 T.support) T.cost (fun z => Complex.exp (W z) * G z - S z)) :
    Control l D (dbar (glue χ Z G S)) := by
  have h₁ := hg.control hd (by simp +contextual)
  have h₂ := hz.control hd (by simp +contextual)
  have h₃ := hs.control hd (by simp +contextual)
  have hv := hd T ht
  have hi := (Decays.correct_exponent hv hiso hexp hout).mul_subexponential hcut
  have h₄ := (Control.single hv hi
    (hχ.mono fun z hz' hn => by simp [hz' hn])).mono (Finset.singleton_subset_iff.mpr ht)
  apply (((h₁.add h₂ hd).add h₃ hd).add h₄ hd).congr
  filter_upwards [h] with z hj
  simp only [hj.formula.2,Pi.add_apply,Pi.mul_apply,mul_comm (dbar χ z)]

end Hilbert16.Gluing

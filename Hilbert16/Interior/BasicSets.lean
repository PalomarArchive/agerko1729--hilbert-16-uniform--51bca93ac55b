module

public import Hilbert16.Interior.Projections
public import Hilbert16.Assembly.Intersection

@[expose] public section

/-!
# Compact analytic presentations (§12.34)

A basic family is the parameterized analytic image of an equation
system on a relatively compact admissible open domain. All analytic
functions used extend locally at every point of a common compact set.
The formula allows projected variables and strict inequalities. It
requires no regularity of the equation locus, of the projection, or
of the choice of parameter.
-/

noncomputable section
open Set
namespace Hilbert16.Projection

variable {α β : Type}
variable {P X Y E F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def output (D : Datum P X Y) (p : α → P) (u : P × X → E) (a : α) : Set E :=
  (fun x => u (p a,x)) '' D.fibre (p a)

structure CompactData (D : Datum P X Y) (u : P × X → E) (K : Set (P × X)) : Prop where
  compact : IsCompact K
  inside : D.dom.U ⊆ K
  eqn : AnalyticOnNhd ℝ D.f K
  margins : ∀ i, AnalyticOnNhd ℝ (D.dom.g i) K
  analytic : AnalyticOnNhd ℝ u K

inductive Basic {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] : (α → Set E) → Prop where
  | of_data {P X Y : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (D : Datum P X Y) (p : α → P) (u : P × X → E) (K : Set (P × X))
    (h : CompactData D u K) : Basic (output D p u)

variable {s : α → Set E}

namespace Basic
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem map (h : Basic s) (f : E → F) (hf : ∀ x, AnalyticAt ℝ f x) :
    Basic (fun a => f '' s a) := by
  obtain ⟨D,p,u,K,h⟩ := h
  have he : (fun a => f '' output D p u a) = output D p (f ∘ u) := by
    funext a
    exact image_image _ _ _
  rw [he]
  exact .of_data _ _ _ K ⟨h.compact,h.inside,h.eqn,h.margins,fun z hz => (hf _).comp (h.analytic z hz)⟩

omit [FiniteDimensional ℝ E] in
theorem reparam (h : Basic s) (b : β → α) : Basic (fun i => s (b i)) := by
  obtain ⟨D,p,u,K,h⟩ := h
  exact .of_data D (p ∘ b) u K h

omit [FiniteDimensional ℝ E] in
theorem equation (h : Basic s) (f : E → F) (hf : ∀ x, AnalyticAt ℝ f x) :
    Basic (fun a => {x ∈ s a | f x = 0}) := by
  obtain ⟨D,p,u,K,h⟩ := h
  let g := fun z => (D.f z,f (u z))
  have hg : AnalyticOnNhd ℝ g K := fun z hz => (h.eqn z hz).prod ((hf _).comp (h.analytic z hz))
  let G := Datum.mk D.dom g (fun z hz => hg _ (h.inside hz))
  have he : (fun a => {x ∈ output D p u a | f x = 0}) = output G p u := by
    ext a x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,he⟩
      exact ⟨y,⟨hy.1,Prod.ext hy.2 he⟩,rfl⟩
    rintro ⟨y,⟨hy,he⟩,rfl⟩
    exact ⟨⟨y,⟨hy,congrArg Prod.fst he⟩,rfl⟩,congrArg Prod.snd he⟩
  rw [he]
  exact .of_data _ _ _ K ⟨h.compact,h.inside,hg,h.margins,h.analytic⟩

omit [FiniteDimensional ℝ E] in
theorem positive (h : Basic s) (f : E → ℝ) (hf : ∀ x, AnalyticAt ℝ f x) :
    Basic (fun a => {x ∈ s a | 0 < f x}) := by
  obtain ⟨D,p,u,K,h⟩ := h
  have hg : AnalyticOnNhd ℝ (f ∘ u) K := fun z hz => (hf _).comp (h.analytic z hz)
  let U := D.dom.restrict (f ∘ u) (fun z hz => hg _ (h.inside hz))
  let G := Datum.mk U D.f (fun z hz => D.analytic z hz.1)
  have he : (fun a => {x ∈ output D p u a | 0 < f x}) = output G p u := by
    ext a x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,he⟩
      exact ⟨y,⟨⟨hy.1,he⟩,hy.2⟩,rfl⟩
    rintro ⟨y,⟨⟨hy,hf⟩,he⟩,rfl⟩
    exact ⟨⟨y,⟨hy,he⟩,rfl⟩,hf⟩
  rw [he]
  exact .of_data _ _ _ K ⟨h.compact,fun _ hz => h.inside hz.1,h.eqn,fun i => Fin.cases hg h.margins i,h.analytic⟩

theorem uniform {s : α → Set ℝ} (h : Basic s) : Uniform s := by
  obtain ⟨D,p,u,K,h⟩ := h
  have hd : D.ComponentBound := D.presentation_basic.bound_of_compact h.compact
    (fun z hz => (h.eqn z hz).prod (analyticAt_pi_iff.mpr fun i => h.margins i z hz)) h.inside
  let f := fun a (x : D.fibre (p a)) => u (p a,x.val)
  have hc (a) : Continuous (f a) := continuous_iff_continuousAt.mpr fun x =>
    (h.analytic _ (h.inside x.property.1)).continuousAt.comp (x := x) (f := fun z : D.fibre (p a) => (p a,z.val))
      (continuousAt_const.prodMk continuous_subtype_val.continuousAt)
  have he : output D p u = fun a => range (f a) := by
    ext a x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
    rintro ⟨y,rfl⟩
    exact ⟨y.val,y.property,rfl⟩
  rw [he]
  exact project hd p f hc

end Basic
end Hilbert16.Projection

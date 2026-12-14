module

public import Hilbert16.Structural

@[expose] public section

/-!
# Compilation of finite real exponential expressions

The degree of nesting is arbitrary. Each exponential introduces
a channel, retaining all earlier channels.
-/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16

variable {E X Y Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

inductive ExpExpr (h : E → X) : (E → ℝ) → Prop
  | input (L : E →L[ℝ] ℝ) : ExpExpr h L
  | leaf (L : X →L[ℝ] ℝ) : ExpExpr h (L ∘ h)
  | const (c : ℝ) : ExpExpr h (fun _ => c)
  | add {u v} (p : ExpExpr h u) (q : ExpExpr h v) : ExpExpr h (u+v)
  | mul {u v} (p : ExpExpr h u) (q : ExpExpr h v) : ExpExpr h (u*v)
  | exp {u} (p : ExpExpr h u) : ExpExpr h (Real.exp ∘ u)

namespace ExpExpr
variable {h : E → X} {u v : E → ℝ}

theorem smul (hu : ExpExpr h u) (c : ℝ) : ExpExpr h (c • u) := (const c).mul hu

theorem neg (hu : ExpExpr h u) : ExpExpr h (-u) := by
  simpa only [neg_one_smul] using hu.smul (-1)

theorem sub (hu : ExpExpr h u) (hv : ExpExpr h v) : ExpExpr h (u-v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem square (hu : ExpExpr h u) : ExpExpr h (u^2) := by rw [pow_two]; exact hu.mul hu

theorem sum {I : Type*} (s : Finset I) {f : I → E → ℝ} (hf : ∀ i ∈ s, ExpExpr h (f i)) :
    ExpExpr h (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact const 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self _ _)).add (ih fun j hj => hf _ (Finset.mem_insert_of_mem hj))

theorem pullZero (he : ExpExpr (fun _ : E => (0:ℝ)) u) (p : Y →L[ℝ] E) (g : Y → Z) :
    ExpExpr g (u ∘ p) := by
  induction he with
  | const c => exact const c
  | input L => exact input (L.comp p)
  | leaf L => exact const (L 0)
  | add _ _ ih ih' => exact ih.add ih'
  | mul _ _ ih ih' => exact ih.mul ih'
  | exp _ ih => exact ih.exp

private def Extends (a : E → X) (b : E → Y) : Prop := ∃ p : Y →L[ℝ] X, a = p ∘ b

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem Extends.refl (a : E → X) : Extends a a := ⟨.id ℝ X,rfl⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem Extends.trans {a : E → X} {b : E → Y} {c : E → Z} (hab : Extends a b) (hbc : Extends b c) :
    Extends a c := by
  obtain ⟨p,rfl⟩ := hab
  obtain ⟨q,rfl⟩ := hbc
  exact ⟨p.comp q,rfl⟩

variable [FiniteDimensional ℝ E]

private def Available (a : E → X) (u : E → ℝ) : Prop :=
  ∀ {W : Type}
      [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (w : E → W),
    Extends a w → JetPoly w (ContinuousLinearMap.id ℝ E) u

private theorem available (a : E → X) (L : X →L[ℝ] ℝ) : Available a (L ∘ a) := by
  rintro W _ _ _ w ⟨p,rfl⟩
  exact JetPoly.linear (L.comp p) (JetPoly.leaf Jet.base)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ X] in
private theorem collect (hf : ExpExpr h u) (a : E → Y) (ha : Extends h a)
    (finish : ∀ {W : Type}
      [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (w : E → W),
      Extends a w → Available w u → Structural univ w v) : Structural univ a v := by
  induction hf generalizing Y with
  | input L => exact finish a (.refl a) fun _ _ => JetPoly.linear L JetPoly.var
  | leaf L => exact finish a (.refl a) fun w hw => available h L w (ha.trans hw)
  | const c => exact finish a (.refl a) fun _ _ => JetPoly.const c
  | add _ _ l r =>
    refine l a ha fun y hy hl => r y (ha.trans hy) fun z hz hr => finish z (hy.trans hz) ?_
    exact fun w hw => (hl w (hz.trans hw)).add (hr w hw)
  | mul _ _ l r =>
    refine l a ha fun y hy hl => r y (ha.trans hy) fun z hz hr => finish z (hy.trans hz) ?_
    exact fun w hw => (hl w (hz.trans hw)).mul (hr w hw)
  | @exp u hu ih =>
    refine ih a ha ?_
    intro W _ _ _ w hw he
    let g := fun t => (w t,Real.exp (u t))
    exact Structural.exp (he w (.refl w)).rational
      (finish g (hw.trans ⟨ContinuousLinearMap.fst ℝ W ℝ,rfl⟩)
        (available g (ContinuousLinearMap.snd ℝ W ℝ)))

theorem structural (hu : ExpExpr h u) : Structural univ h u :=
  collect hu h (.refl h) fun w _ hw => .stop (hw w (.refl w)).rational

end ExpExpr
end Hilbert16

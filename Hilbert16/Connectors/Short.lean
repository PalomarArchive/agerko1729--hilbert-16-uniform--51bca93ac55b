module

public import Hilbert16.Connectors.Frame
public import Hilbert16.Connectors.Passage
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! # Arbitrarily short connectors with fixed orientation and fixed transfer -/

namespace Hilbert16.Connector

open Dulac Set Filter Function
open scoped Topology

noncomputable section

variable {d : ℕ}

theorem small_near (A : Transfer d) (p : Data d) {q : Plane} (h : 0 < val p.1 q) :
    ∀ᶠ y in 𝓝 (q,q), ‖normalize p y.1 (size y.1 y.2)‖ < A.radius / 2 := by
  let f := fun y : Plane × Plane => (p,y.1,size y.1 y.2)
  have hf : ContinuousAt f (q,q) := by unfold f size; fun_prop
  have he : f (q,q) = (p,q,0) := by simp [f,size]
  let N := fun x : Data d × Plane × ℝ => normalize x.1 x.2.1 x.2.2
  have hc : ContinuousAt N (p,q,0) := (analytic_normalize _ h.ne').continuousAt
  have hn : N (f (q,q)) = 0 := by rw [he]; exact normalize_zero p h.ne'
  exact (hc.comp_of_eq hf he).norm.eventually_lt continuousAt_const (by simpa [hn] using half_pos A.pos)

/-- Normalized physical data and the exact transfer equation. -/
def Match (A : Transfer d) (p : Data d) (l : Label) (q e : Plane) : Prop :=
  admissible A (orient l p) (frame l q) (frame l e) ∧
    residual A (orient l p) (frame l q) (frame l e) = 0

theorem short (A : Transfer d) {p : Data d} {γ : ℝ → Plane}
    (hγ : ∀ s, HasDerivAt γ (system p (γ s)) s) {i : Bool} {t : ℝ}
    (h : Geometry.axis i (system p (γ t)) ≠ 0) :
    ∃ b : Bool, ∃ δ > (0:ℝ), ∀ u v, t-δ < u → u < v → v < t+δ →
      Match A p (i,b) (γ u) (γ v) ∧
        ∀ s ∈ Icc u v, 0 < val (orient (i,b) p).1 (frame (i,b) (γ s)) := by
  obtain ⟨b,hb⟩ := orient_positive h
  let l := (i,b)
  let P := orient l p
  let g := frame l ∘ γ
  have hg (s) : HasDerivAt g (system P (g s)) s := by
    rw [show system P (g s) = frame l (system p (γ s)) from orient_field ..]
    exact (frame l).hasFDerivAt.comp_hasDerivAt s (hγ s)
  have hp : ∀ᶠ s in 𝓝 t, 0 < val P.1 (g s) :=
    continuousAt_const.eventually_lt ((analytic_val_at _ _).continuousAt.comp (hg t).continuousAt) hb
  have hc := (hg t).continuousAt
  have hh : Tendsto (fun w : ℝ × ℝ => (g w.1,g w.2)) (𝓝 (t,t)) (𝓝 (g t,g t)) :=
    ((hc.comp_of_eq continuousAt_fst rfl).prodMk (hc.comp_of_eq continuousAt_snd rfl)).tendsto
  obtain ⟨B,hB,C,hC,he⟩ := mem_nhds_prod_iff.mp (hh.eventually (small_near A P hb))
  obtain ⟨δ,hδ,hm⟩ := Metric.eventually_nhds_iff.mp (hp.and (inter_mem hB hC))
  refine ⟨b,δ,hδ,fun u v hu huv hv => ?_⟩
  have hs {s} (h : s ∈ Icc u v) := hm (show dist s t < δ by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [h.1,h.2])
  have hv' : ∀ s ∈ Icc u v, 0 < val P.1 (g s) := fun _ h => (hs h).1
  have he₀ := left_mem_Icc.mpr huv.le
  have he₁ := right_mem_Icc.mpr huv.le
  have ha : admissible A P (g u) (g v) :=
    ⟨hv' _ he₀,mono (fun s _ => hg s) hv' he₀ he₁ huv,he (a := (u,v)) ⟨(hs he₀).2.1,(hs he₁).2.2⟩⟩
  exact ⟨⟨ha,exact_match A huv (fun s _ => hg s) hv' ha⟩,hv'⟩

/-- A single connector transfer for each degree suffices at every
regular event of every real polynomial system, without a
coefficient norm or a lower bound on velocity. -/
theorem polynomial_connectors (d : ℕ) :
    ∃ A : Transfer d, ∀ P Q : Poly, P.totalDegree ≤ d → Q.totalDegree ≤ d →
      ∃ p : Data d, system p = field P Q ∧
        ∀ (γ : ℝ → Plane), (∀ s, HasDerivAt γ (field P Q (γ s)) s) →
        ∀ t, field P Q (γ t) ≠ 0 → ∃ l : Label, ∃ δ > (0:ℝ),
          ∀ u v, t-δ < u → u < v → v < t+δ → Match A p l (γ u) (γ v) ∧
            ∀ s ∈ Icc u v, 0 < val (orient l p).1 (frame l (γ s)) := by
  obtain ⟨A⟩ := transfer d
  refine ⟨A,fun P Q hp hq => ?_⟩
  obtain ⟨p,he⟩ := polynomial_system hp hq
  refine ⟨p,he,?_⟩
  rw [← he]
  intro γ hγ t ht
  obtain ⟨i,hi⟩ : ∃ i, Geometry.axis i (system p (γ t)) ≠ 0 := by
    by_cases h : (system p (γ t)).1 = 0
    · exact ⟨false,fun he' => ht (Prod.ext h he')⟩
    exact ⟨true,h⟩
  obtain ⟨b,h⟩ := short A hγ hi
  exact ⟨(i,b),h⟩

end
end Hilbert16.Connector

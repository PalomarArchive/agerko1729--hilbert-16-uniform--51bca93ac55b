module

public import Hilbert16.Interior.Terminal

@[expose] public section

/-!
# Reduction to geometric subdivision and hereditary finiteness

This supplies the ordinary parameters and the entire ambient
space of each matching system. The remaining geometric input
comprises the bounded boundary subdivision and the inclusion
of each required passage in a tested scalar chart.
-/

namespace Hilbert16.Interior

open Dulac Set Function Assembly
noncomputable section

abbrev Ambient (d : ℕ) (P : Type) := (Connector.Label → Connector.Data d) × P

def data (d : ℕ) (A B : Poly) :=
  Classical.epsilon (fun v : Connector.Data d => Connector.system v = field A B)

theorem data_correct {d : ℕ} {A B : Poly} (ha : A.totalDegree ≤ d) (hb : B.totalDegree ≤ d) :
    Connector.system (data d A B) = field A B :=
  Classical.epsilon_spec (Connector.polynomial_system ha hb)

variable (d : ℕ) (P α : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]

def project (l : Connector.Label) : Ambient d P →L[ℝ] Connector.Data d :=
  (ContinuousLinearMap.proj l).comp (ContinuousLinearMap.fst ℝ _ _)

def param (f : Poly → Poly → P) (A B : Poly) : Ambient d P :=
  (fun l => Connector.orient l (data d A B),f A B)

structure Atlas where
  count : ℕ
  exceptions : ℕ
  size : ℕ
  ordinary : Poly → Poly → P
  chart : Fin size → Terminal (Ambient d P)
  cells : ∀ A B : Poly, A.totalDegree ≤ d → B.totalDegree ≤ d → A ≠ 0 →
    Geometry.Subdivision (Metric.ball 0 1) α count exceptions (field A B)
  fits : ∀ (A B : Poly) (hA : A.totalDegree ≤ d) (hB : B.totalDegree ≤ d) (hn : A ≠ 0)
    (i : α) (x y : Plane), Surface.Runs (field A B) ((cells A B hA hB hn).cell i) x y →
    ∃ U, ((cells A B hA hB hn).cell i) ⊆ U ∧ Fits chart (param d P ordinary A B) (field A B) U x y

variable {d P α} (A : Atlas d P α)

def Atlas.prepared : Prepared d (Ambient d P) (Store A.chart) α (Choice A.size) where
  n := A.count
  m := A.exceptions
  param := param d P A.ordinary
  project := project d P
  fieldData P Q hP hQ := ⟨data d P Q,data_correct hP hQ,fun _ => rfl⟩
  cells := A.cells
  interior := rules A.chart d
  serves P Q hP hQ hn i _ _ x _ y _ hr := by
    obtain ⟨U,hu,hfit⟩ := A.fits P Q hP hQ hn i x y hr
    apply serves A.chart d hfit
    obtain ⟨T,γ,ht,hx,hy,h⟩ := hr
    exact ⟨T,γ,ht,hx,hy,fun t ht => ⟨(h t ht).1,hu (h t ht).2⟩⟩

theorem Atlas.systems [FiniteDimensional ℝ P] (B : Connector.Transfer d)
    (hf : ∀ w : A.prepared.Words, (system (A.prepared.rules B w)).HF) : PreparedSystems d :=
  ⟨Ambient d P,Store A.chart,α,Choice A.size,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,A.prepared,B,hf⟩

end
end Hilbert16.Interior

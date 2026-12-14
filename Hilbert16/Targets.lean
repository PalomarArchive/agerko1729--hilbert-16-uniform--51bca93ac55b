module

public import Hilbert16.Matching
public import Hilbert16.Rank
public import Hilbert16.Separation

@[expose] public section

/-!
# Rank and separation from local mismatch identities (§13.9)

Each field and word have one endpoint map on their whole fibre.
Only its germ at a target needs the transfer interpretation. Rank
there follows from the cyclic system. Analytic continuation along
the regular chart gives separation even at nonphysical points.
-/

namespace Hilbert16.Word

open Dulac Set Function Filter
open scoped Topology

variable (w : Word) (P Q : Poly)

def HasMismatch : Prop :=
  ∃ E : w.X → Plane, AnalyticOnNhd ℝ E (w.system.slice (w.param P Q)).U ∧
    ∀ C ∈ inSquare P Q, ∀ x ∈ w.system.fibre (w.param P Q), w.target P Q C x →
      Nonempty (CyclicMismatch (w.system.eqn (w.param P Q)) E C x)

theorem rank_separation (h : w.HasMismatch P Q) : w.Rank P Q ∧ w.Separation P Q := by
  obtain ⟨E, hE, hm⟩ := h
  let p := w.param P Q
  have hlocal (C : Set Plane) (hC : C ∈ inSquare P Q) (x : w.X)
      (hx : x ∈ w.system.fibre p) (ht : w.target P Q C x) :
      Surjective (fderiv ℝ (w.system.eqn p) x) ∧
        ∀ᶠ y in 𝓝 x, w.system.eqn p y = 0 → E y ∈ C := by
    obtain ⟨M⟩ := hm C hC x hx ht
    exact M.rank (w.system.analytic_eqn p x hx.1) hx.2
  constructor
  · intro C hC x hx ht
    rw [jac_eq (w.system.analytic _ hx.1)]
    exact (hlocal C hC x hx ht).1
  · intro i u v C D hC hD hu hv he
    let S := w.chart i
    have hold (z : S.fibre p) : z.val ∈ w.system.fibre p :=
      ((w.system.mem_chart _ _ _).mp z.property).1
    have ha : ∀ᶠ z in 𝓝 u, E z.val ∈ C := by
      have := (hlocal C hC u.val (hold u) hu).2
      filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually this] with z hz
      exact hz z.property.2
    have hb : E v.val ∈ D := (hlocal D hD v.val (hold v) hv).2.self_of_nhds v.property.2
    exact regular_separation (S.slice p).isOpen (S.analytic_eqn p)
      (S.rank_slice (w.system.chart_fullRank _) p) (fun x hx => hE x hx.1)
      he hC.1.1 hD.1.1 ha hb

end Hilbert16.Word

namespace Hilbert16.Family

theorem separates_of_mismatch (F : Family) {d : ℕ}
    (h : ∀ P Q : Dulac.Poly, P.totalDegree ≤ d → Q.totalDegree ≤ d →
      ∀ i, (F.word i).HasMismatch P Q) : F.Separates d :=
  fun P Q hp hq i => (F.word i).rank_separation P Q (h P Q hp hq i)

end Hilbert16.Family

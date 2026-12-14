module

public import Hilbert16.Flags.DeckDraft
public import Hilbert16.Flags.ArcRequest

@[expose] public section

/-! Finite contact of analytic curves on a real slice.
Contact is maintained upon applying a common analytic
implicit section near that slice. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
namespace Deck
variable {φ ψ ξ : ℂ → ι → ℂ} {z : ℂ} {a : ℝ} {d k : ℕ}


structure Contact (k : ℕ) (φ ψ : ℂ → Y) (a : ℝ) : Prop where
  left : AnalyticAt ℂ φ a
  right : AnalyticAt ℂ ψ a
  agrees : ∀ j ≤ k,iteratedDeriv j φ (a:ℂ) = iteratedDeriv j ψ (a:ℂ)

namespace Contact

theorem base (h : Contact k φ ψ a) : φ a = ψ a := by simpa using h.agrees 0 (by omega)

theorem symm (h : Contact k φ ψ a) : Contact k ψ φ a := ⟨h.right,h.left,fun j hj => (h.agrees j hj).symm⟩

theorem trans (h : Contact k φ ψ a) (g : Contact k ψ ξ a) : Contact k φ ξ a :=
  ⟨h.left,g.right,fun j hj => (h.agrees j hj).trans (g.agrees j hj)⟩

theorem axis (hφ : AnalyticAt ℂ φ a) (hψ : AnalyticAt ℂ ψ a)
    (he : φ ∘ Complex.ofReal =ᶠ[𝓝 a] ψ ∘ Complex.ofReal) : Contact k φ ψ a := by
  refine ⟨hφ,hψ,fun j _ => funext fun i => ?_⟩
  have hh : traceAxis φ i =ᶠ[𝓝 a] traceAxis ψ i := he.fun_comp (fun w => w i)
  rw [← traceAxis.jet i hφ,← traceAxis.jet i hψ,hh.iteratedDeriv_eq]

theorem forecast (h : Contact k φ ψ z.re) (hd : d+2 ≤ k) : predict d φ z = predict d ψ z := by
  funext i;rw [predict_eq,predict_eq,h.base]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [traceAxis.jet i h.left,traceAxis.jet i h.right,h.agrees _ (by omega : j.val+1 ≤ k)]

theorem scalar (h : Contact k φ ψ a) {H : ℂ × (ι→ℂ) → ℂ} (ht : AnalyticAt ℂ H ((a:ℂ),ψ a))
    {j : ℕ} (hj : j ≤ k) :
    iteratedDeriv j (fun z => H (z,φ z)) (a:ℂ) = iteratedDeriv j (fun z => H (z,ψ z)) (a:ℂ) := by
  by_cases he : j=0
  · subst j;simp [h.base]
  have hc := DiscEstimate.arc_contact h.left h.right ht (Nat.pos_of_ne_zero he) (fun t h' => h.agrees t (h'.le.trans hj))
  rw [h.agrees j hj,sub_self,← Prod.zero_eq_mk,map_zero,sub_eq_zero] at hc
  exact hc

theorem through (h : Contact k φ ψ a) {H : ℂ × (ι→ℂ) → (ι→ℂ)} (ht : AnalyticAt ℂ H ((a:ℂ),ψ a)) :
    Contact k (fun z => H (z,φ z)) (fun z => H (z,ψ z)) a := by
  have hφ : AnalyticAt ℂ (fun z => H (z,φ z)) a := ht.comp_of_eq (analyticAt_id.prod h.left) (by simp [h.base])
  have hψ : AnalyticAt ℂ (fun z => H (z,ψ z)) a := ht.comp_of_eq (analyticAt_id.prod h.right) rfl
  refine ⟨hφ,hψ,fun j hj => funext fun i => ?_⟩
  let π := (ContinuousLinearMap.proj i : Y →L[ℂ] ℂ)
  rw [← DiscEstimate.project_jet hφ,← DiscEstimate.project_jet hψ]
  exact h.scalar ((π.analyticAt _).comp ht) hj

end Contact

end Deck

end Hilbert16.Flags.Layout

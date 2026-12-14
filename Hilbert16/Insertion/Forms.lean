module

public import Hilbert16.Insertion.Scales
public import Hilbert16.Flags.RegularLayout

@[expose] public section

/-! Exponentiating linear combinations of nodes in an enlarged frame. -/

noncomputable section
open Filter Function Set Topology
open scoped Classical
namespace Hilbert16.Insertion.System
open Flags Elimination
variable {α : Type} (D : System α)

theorem scale_form (j : Fin (D.n+1)) : D.node j ∈ D.W.forms := by
  have h := D.W.scale_mem j.rev
  change D.node j.rev.rev ∈ _ at h
  simpa only [Fin.rev_rev] using h

theorem forms {z : α → ℝ} (hz : z ∈ Submodule.span ℝ (↑D.f.nodes : Set (α → ℝ))) :
    ∃ u, Represents D.f z u ∧ u ∈ D.W.forms := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨j,hj⟩ := D.M.index.surjective ⟨z,h⟩
      have he : D.M.scale j = z := congrArg Subtype.val hj
      exact ⟨D.node j,he ▸ D.spec j,D.scale_form j⟩
    let i : ↥D.f.ordinary := ⟨z,h⟩
    let u := ordinary D.f i
    exact ⟨u,⟨u.analyticAt,fun _ _ => rfl⟩,0,ContinuousLinearMap.proj i,0,fun q => by simp [u,ordinary]⟩
  | zero => exact ⟨0,⟨fun _ => analyticAt_const,fun _ _ => rfl⟩,D.W.forms.zero_mem⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨u,⟨hu,he⟩,hm⟩ := hx
    obtain ⟨v,⟨hv,hh⟩,hn⟩ := hy
    exact ⟨u+v,⟨fun _ => (hu _).add (hv _),fun a h => congrArg₂ (·+·) (he a h) (hh a h)⟩,
      D.W.forms.add_mem hm hn⟩
  | smul r _ _ hx =>
    obtain ⟨u,⟨hu,he⟩,hm⟩ := hx
    exact ⟨r • u,⟨fun _ => (hu _).const_smul,fun a h => congrArg (r • ·) (he a h)⟩,
      D.W.forms.smul_mem r hm⟩

theorem form {z : α → ℝ} {u : Space D.f → ℝ} (h : Represents D.f z u)
    (hz : z ∈ Submodule.span ℝ (↑D.f.nodes : Set (α → ℝ))) : u ∈ D.W.forms := by
  obtain ⟨v,hv,hm⟩ := D.forms hz
  rwa [D.full.unique h.1 hv.1 (fun a ha => (h.2 _ ha).trans (hv.2 _ ha).symm)]

theorem exponential {u : Space D.f → ℝ} (hm : u ∈ D.W.forms) : D.chart.Monomial (Real.exp ∘ u) := by
  obtain ⟨a,L,b,h⟩ := hm
  have ht : Tendsto (fun q : ℕ × D.box.Y => Real.exp (L q.2 + b)) D.box.slices
      (𝓝 (Real.exp (L D.box.b + b))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (((L.continuous.tendsto _).comp tendsto_snd).add_const b)
  refine ⟨a,_,(Real.exp_pos _).ne',ht.congr' (Eventually.of_forall fun q => ?_)⟩
  change Real.exp (L q.2 + b) = Real.exp (u (D.box.slice q)) / Real.exp (-D.W.charge a (D.box.slice q))
  rw [h,Real.exp_add (-D.W.charge a _),mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  rfl

end Hilbert16.Insertion.System

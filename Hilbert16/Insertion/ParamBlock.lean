module

public import Hilbert16.Insertion.AddParams

@[expose] public section

/-! A block of any finite dimension, without passing to a
subsequence when the parameters already converge. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {K : GraphRules}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a : ℕ → V} {hg : K.good G}

namespace AddParams
variable (P : AddParams G hg a) (h : K.Parameters)

def append (u : ℕ → ℝ) {c : ℝ} (hu : Tendsto u atTop (𝓝 c)) : AddParams G hg (fun i => (a i,u i)) := by
  let R : Parameter := ⟨id,strictMono_id,u,c,hu⟩
  let H := R.graph P.H
  have hh := (h P.H P.good R).1
  let s := (P.split.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans (ContinuousLinearEquiv.prodAssoc ℝ _ _ _)
  let q := P.old.comp (R.old P.box)
  refine ⟨R.box P.box,H,hh,P.free,s,q,fun z => P.exact_old _,fun z => P.agree (R.old P.box z),P.hit,
    fun i => Prod.ext (P.extra i) rfl,?_⟩
  intro L U
  have hp := P.program L U
  have ht := Program.param (Vertex.of P.good) L (pulled U P.old) R hh
  refine (Program.append strictMono_id hp ht).restrict ?_
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨_,⟨_,hu,rfl⟩,rfl⟩

include h
theorem exists_dim (hg : K.good G) (n : ℕ) :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = n → ∀ (a : ℕ → V) (v : V), Tendsto a atTop (𝓝 v) → Nonempty (AddParams G hg a) := by
  induction n with
  | zero =>
    intro V _ _ _ hdim a v _
    have : Subsingleton V := Module.finrank_zero_iff.mp hdim
    exact ⟨empty hg a⟩
  | succ n ih =>
    intro V _ _ _ hd a v hv
    let e : V ≃L[ℝ] (Fin n → ℝ) × ℝ := ContinuousLinearEquiv.ofFinrankEq (by
      rw [hd,Module.finrank_prod]; simp)
    have ht := (e.continuous.tendsto v).comp hv
    obtain ⟨P⟩ := ih (Fin n → ℝ) (by simp) _ _ ht.fst_nhds
    exact ⟨(P.append h _ ht.snd_nhds).change e.symm (fun i => e.symm_apply_apply _)⟩

theorem build (hg : K.good G) {v : V} (ha : Tendsto a atTop (𝓝 v)) : Nonempty (AddParams G hg a) :=
  exists_dim h hg _ V rfl a v ha

end AddParams
end Hilbert16.Insertion

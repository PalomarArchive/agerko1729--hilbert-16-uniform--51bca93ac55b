module

public import Hilbert16.Insertion.Shifted

@[expose] public section

/-! Reading an entire old layout over the new anchors. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Flags
variable {α : Type} {D : System α} {q : ℕ → Space D.f}

structure Reanchor (D : System α) (q : ℕ → Space D.f) where
  total : D.Total
  σ : ℕ → ℕ
  inc : StrictMono σ
  x : ℕ → α
  hit : ∀ i, read D.f (x i) = q (σ i)
  motion : Motion D.M (map x atTop)
  decided : D.f.Decided (map x atTop)

theorem System.reanchor (h : D.Total) {c : Y D.f}
    (ht : Tendsto q atTop (D.box.free ×ˢ 𝓝 c)) : Nonempty (Reanchor D q) := by
  choose a ha he using fun i => h (q i)
  have hq : read D.f ∘ a = q := funext he
  rw [← hq] at ht
  have S : Shifted D a c := ⟨Eventually.of_forall ha,tendsto_fst.comp ht,tendsto_snd.comp ht⟩
  obtain ⟨σ,hs,hd⟩ := S.subseq
  have hk : map (a ∘ σ) atTop ≤ map a atTop := by rw [← map_map]; exact map_mono hs.tendsto_atTop
  exact ⟨h,σ,hs,a ∘ σ,fun _ => he _,S.motion hk,hd⟩

namespace Reanchor
variable (R : Reanchor D q)

abbrev shifted : System α := ⟨D.f,R.x,D.n,R.motion.layout R.decided,
  Eventually.of_forall fun _ => by exact mem_of_superset univ_mem (fun p _ => R.total p)⟩

theorem exact_node (i : Fin (D.n+1)) : R.shifted.node i = D.node i :=
  D.equal (R.shifted.spec i) (D.spec i)

theorem mono (a : Exponent (D.n+1)) : R.shifted.W.monomial a = D.W.monomial a := by
  have he : R.shifted.W.Z = D.W.Z := funext fun j => R.exact_node j.rev
  exact congrArg (fun (Z : Fin (D.n+1) → Space D.f → ℝ) z =>
    Real.exp (-(∑ i, ofLex a i • Z i) z)) he

end Reanchor
end Hilbert16.Insertion

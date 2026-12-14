module

public import Hilbert16.Flags.FamilyAtoms
public import Hilbert16.Flags.ConstantCenter
public import Hilbert16.Transfer.Comparable.Plain

@[expose] public section

/-! Center and concentration for an unshifted convergent
expression, including all its zero-prefix descendants. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open Exponent
open scoped Classical
variable {q : ℕ} {P I : Type} [Fintype P] [Fintype I] {g : Y → ℂ}

theorem center_generated (h : q ≤ n+1) (a : Generators q P I) (u : P) (hu : ∀ p, p = u)
    (hz : a.shift u=0) {F : P → Space Y I ℂ → ℂ} (hf : ∀ y, F u (y,0) = g y)
    (ha : ∀ y ∈ J, ∀ i, AnalyticAt ℂ (F i) (y,0)) :
    (Tree.generated h a F).Clean ∧ (Tree.generated h a F).centerValue = g ∧
    ∀ A > (0:ℝ), (∀ j, Buffers A (extend h (a.step j))) →
      L.ConcentratesAll A bg J (Tree.generated h a F) h := by
  induction q generalizing P I with
  | zero =>
    refine ⟨rfl,?_,fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩
    change (fun y => ∑ p, F p (y,0)) = g
    funext y
    rw [Finset.sum_eq_single u (fun i _ hi => (hi (hu i)).elim) (by simp),hf]
  | succ q ih =>
    let h' := (Nat.le_succ q).trans h
    let D := Tree.generated h a F
    have he : a.level (u,[]) = 0 := by simp [Generators.level,Generators.index,Generators.advance,Generators.front,hz]
    have hm : 0 ∈ range a.level := ⟨(u,[]),he⟩
    let v : ↥(a.pieces 0) := ⟨(u,[]),a.mem_pieces.mpr he⟩
    have hv (p : ↥(a.pieces 0)) : p = v := by
      refine Subtype.ext (Prod.ext (hu _) (a.level_eq _ ?_))
      rw [a.mem_pieces.mp p.2,hu p.1.1,hz,head_zero]
    have hz' : (a.child 0).shift v = 0 := by
      simp [Generators.child,v,Generators.index,Generators.advance,Generators.front,hz]
    have hf' (y) : a.fn F 0 v (y,0) = g y := by
      have hb : a.flatten ((y,0),0) = (y,(0:I → ℂ)) := by ext <;> simp [Generators.flatten]
      have hh (b : Fin 0 → Space (Space Y a.Dormant ℂ) a.Active ℂ) :
          iteratedFDeriv ℂ 0 (a.mixed F u) ((y,0),0) b / ((0:ℕ).factorial:ℂ) = g y := by
        rw [iteratedFDeriv_zero_apply,Generators.mixed]
        simp only [Nat.factorial_zero,Nat.cast_one,div_one,Function.comp_apply,hb,hf]
      exact hh _
    have hi := ih h' (a.child 0) v hv hz' hf' (fun y hy => a.fn_analytic (ha y hy) 0)
    have hd : D.next 0 = Tree.generated h' (a.child 0) (a.fn F 0) := by
      unfold D
      rw [Tree.generated,Tree.next,ite_eq_left hm]
    rw [← hd] at hi
    have hc : D.centerValue=g := hi.2.1
    refine ⟨⟨?_,hi.1⟩,hc,?_⟩
    · rintro _ ⟨p,rfl⟩
      simpa only [hu p.1,hz,head_zero] using a.level_le p
    intro A hA hb β m _ B U p T ord K hK
    refine ⟨?_,hi.2.2 A hA (fun j => ?_) T hK⟩
    · intro k hk y hy ht
      have hr : Tendsto (a.inputs (character (T.stack h))) k (𝓝 0) :=
        tendsto_pi_nhds.mpr fun j => (T.character_small h hA (a.pos j) (hb j) 0).mono_left (hk.trans (T.annulus_zone _ _))
      have ht' := (ha _ (hK.subset hy) u).continuousAt.tendsto.comp (ht.prodMk_nhds hr)
      rw [hf] at ht'
      change Tendsto _ k (𝓝 (D.centerValue y))
      rw [hc,T.generated_eval]
      refine ht'.congr' (.of_forall fun x => ?_)
      unfold Moving.read Generators.read
      rw [Finset.sum_eq_single u (fun i _ hi => (hi (hu i)).elim) (by simp),hz]
      simp
    change Buffers A (extend h' (tail (a.step j.val)))
    rw [extend_tail h j.2]
    exact hb j.val

end Hilbert16.Flags.Layout

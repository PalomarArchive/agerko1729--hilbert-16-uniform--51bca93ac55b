module

public import Hilbert16.Flags.FeedAtom

@[expose] public section

/-! The zero branch of a generated expression independent of its small variables. -/

noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Flags.Generated.Generators
open Exponent
variable {n : ℕ} {P I : Type} (a : Generators (n+1) P I)

theorem head_advance (w : List a.Active) : 0 ≤ head (a.front.advance w) := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih =>
    exact add_nonneg (a.active_pos i).le ih

lemma level_le (u : P × List a.Active) : head (a.shift u.1) ≤ a.level u :=
  le_add_of_nonneg_right (a.head_advance _)

lemma level_eq (u : P × List a.Active) (h : a.level u ≤ head (a.shift u.1)) : u.2 = [] := by
  obtain ⟨p,w⟩ := u
  cases w with
  | nil => rfl
  | cons i w =>
    exact ((lt_add_of_pos_right _ (add_pos_of_pos_of_nonneg (a.active_pos i) (a.head_advance w))).not_ge h).elim

end Hilbert16.Flags.Generated.Generators

namespace Hilbert16.Transfer.Tree
open Flags Flags.Layout Exponent Generated
variable {n q : ℕ} {Y P I : Type}

def Stationary (g : Y → ℂ) : {q : ℕ} → Tree n Y q → Prop
  | 0,D => ∀ σ,D.values σ = g
  | _+1,D => 0 ∈ lowerBounds D.support.set ∧ D.root = g ∘ Prod.snd ∧ Stationary g (D.next 0)

variable {g : Y → ℂ} {D : Tree n Y q}

theorem Stationary.clean (h : D.Stationary g) : D.Clean := by
  induction q with
  | zero => exact (h false).trans (h true).symm
  | succ q ih => exact ⟨h.1,ih h.2.2⟩

theorem Stationary.center (h : D.Stationary g) : D.centerValue = g := by
  induction q with
  | zero => exact h true
  | succ q ih => exact ih h.2.2

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype P] [Fintype I]

lemma stationary_generated (h : q ≤ n+1) (a : Generators q P I) (u : P) (hu : ∀ p, p=u)
    (hz : a.shift u=0) {F : P → Space Y I ℂ → ℂ} (hf : F u = g ∘ Prod.fst) :
    (generated h a F).Stationary g := by
  induction q generalizing P I with
  | zero =>
    intro σ
    change (fun y => ∑ p, F p (y,0)) = g
    funext y
    rw [Finset.sum_eq_single u (fun i _ hi => (hi (hu i)).elim) (by simp),hf]
    rfl
  | succ q ih =>
    have he : a.level (u,[]) = 0 := by simp [Generators.level,Generators.index,Generators.advance,Generators.front,hz]
    have hm : 0 ∈ range a.level := ⟨(u,[]),he⟩
    let v : ↥(a.pieces 0) := ⟨(u,[]),a.mem_pieces.mpr he⟩
    have hv (p : ↥(a.pieces 0)) : p = v := by
      refine Subtype.ext (Prod.ext (hu _) (a.level_eq _ ?_))
      rw [a.mem_pieces.mp p.2,hu p.1.1,hz,head_zero]
    have hz' : (a.child 0).shift v = 0 := by
      simp [Generators.child,v,Generators.index,Generators.advance,Generators.front,hz]
    have hf' : a.fn F 0 v = g ∘ Prod.fst := by
      funext x
      have hh (b : Fin 0 → Space (Space Y a.Dormant ℂ) a.Active ℂ) :
          iteratedFDeriv ℂ 0 (a.mixed F u) (x,0) b / ((0:ℕ).factorial:ℂ) = g x.1 := by
        rw [iteratedFDeriv_zero_apply,Generators.mixed,hf]
        simp only [Nat.factorial_zero,Nat.cast_one,div_one]
        rfl
      exact hh _
    refine ⟨?_,?_,?_⟩
    · rintro _ ⟨p,rfl⟩
      simpa only [hu p.1,hz,head_zero] using a.level_le p
    · funext x
      change generatedFn h a F x = _
      unfold generatedFn Generators.read
      rw [Finset.sum_eq_single u (fun i _ hi => (hi (hu i)).elim) (by simp),hf,hz]
      simp
    rw [generated,next,ite_eq_left hm]
    exact ih _ _ v hv hz' hf'

end Hilbert16.Transfer.Tree

namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {A : ℝ} {D : Tree n Y q} {g : Y → ℂ}

theorem concentrates_stationary (hd : D.Stationary g) (hg : AnalyticOnNhd ℂ g J) (h : q ≤ n+1) :
    L.ConcentratesAll A bg J D h := by
  induction q with
  | zero =>
    intro β m _ B U p T ord K hi
    trivial
  | succ q ih =>
    intro β m _ B U p T ord K hi
    refine ⟨?_,ih hd.2.2 _ T hi⟩
    intro k _ y hy ht
    rw [hd.center,hd.2.1]
    exact (hg _ (hi.subset hy)).continuousAt.tendsto.comp ht

end Hilbert16.Flags.Layout

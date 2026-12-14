module

public import Hilbert16.Transfer.Tree.Fits

@[expose] public section

/-! A convergent combination of analytic functions on a
fixed ordinary domain and finitely many positive monomials
gives a single tree for all cutoffs and tests. -/

noncomputable section
namespace Hilbert16.Transfer

open Filter Set Topology Flags
variable {n q : ℕ} {Y : Type}

open Generated Layout
open scoped Classical
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {P I : Type} [Fintype P] [Fintype I]
  {J : Set Y} {H : P → Space Y I ℂ → ℂ}

namespace Tree

def generatedFn (h : q ≤ n+1) (a : Generators q P I) (H : P → Space Y I ℂ → ℂ)
    (x : Point n Y) : ℂ :=
  a.read (character (fun j (x : Point n Y) => x.1 (down h j))) H x.2 x

def generated : {q : ℕ} → {P I : Type} → [Fintype P] → [Fintype I] → (q ≤ n+1) →
    Generators q P I → (P → Space Y I ℂ → ℂ) → Tree n Y q
  | 0, _, _, _, _, _, _, H => .tip (fun y => ∑ u, H u (y,0))
  | _+1, _, _, _, _, h, a, H =>
    .step (generatedFn h a H) ⟨range a.level,a.parents⟩ fun t =>
      if t ∈ range a.level then generated ((Nat.le_succ _).trans h) (a.child t) (a.fn H t) else 0

lemma generated_legal (h : q ≤ n+1) (a : Generators q P I) (ha : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0)) :
    Legal J (generated h a H) := by
  induction q generalizing P I with
  | zero =>
    exact fun _ y hy => Finset.analyticAt_fun_sum _ (fun u _ =>
      (ha _ hy u).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
  | succ q ih =>
    rw [generated,Legal]
    refine ⟨fun _ ht => ite_eq_right ht,fun t => ?_⟩
    split
    · exact ih _ _ (fun _ hy => a.fn_analytic (ha _ hy) t)
    exact legal_zero J

end Tree
end Hilbert16.Transfer

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


open Transfer Generated
open scoped Classical
variable {q : ℕ} {Y I P' : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype P'] [Fintype I]
  {J : Set Y} {ord : β × ℂ → Y} {H : P' → Space Y I ℂ → ℂ}

lemma generated_eval (h : q ≤ n+1) (a : Generators q P' I) :
    T.eval ord (Tree.generated h a H).root = T.read h a H ord := by
  cases q with
  | zero =>
    have he : IsEmpty I := ⟨fun i => by
      have ht := a.pos i
      rw [Subsingleton.elim (a.step i) 0] at ht
      exact lt_irrefl _ ht⟩
    funext x
    change (∑ u, H u (ord x,0)) = ∑ u, character (T.stack h) (.ofAdd (a.shift u)) x *
      H u (ord x,a.inputs (character (T.stack h)) x)
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Subsingleton.elim (a.shift u) 0,Subsingleton.elim (a.inputs _ x) 0]
    simp
  | succ q => rfl

theorem fits_generated (T : L.Moving m A B U p) [m.NeBot] (h : q ≤ n+1) (a : Generators q P' I)
    (hA : 0 < A) (hb : ∀ j, Buffers A (extend h (a.step j)))
    (ho : T.OnBand ord J 0) (ha : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0)) :
    T.Fits ord (Tree.generated h a H) h := by
  induction q generalizing P' I with
  | zero => trivial
  | succ q ih =>
    have ht := ho.higher (Fin.zero_le (top h))
    rw [Tree.generated,Fits,FitsOn]
    refine ⟨(T.regular_read a h hA hb ht ha).row,fun t => ?_,fun d ε he => ?_⟩
    · split
      · refine ih _ _ ?_ (fun _ hy => a.fn_analytic (ha _ hy) t)
        intro j
        change Buffers A (extend _ (Exponent.tail (a.step j.val)))
        rw [extend_tail h j.2]
        exact hb j.val
      exact T.fits_zero _ _
    have hz := T.extraction_read a h ht ha he d
    have hh : T.partialSum ord (top h) (a.cut d) (fun t =>
        if t ∈ range a.level then Tree.generated ((Nat.le_succ _).trans h) (a.child t) (a.fn H t) else 0) =
        ∑ t ∈ a.cut d, Expansion.weight (T.Z (top h)) (-t) *
          T.read ((Nat.le_succ _).trans h) (a.child t) (a.fn H t) ord := by
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [ite_eq_left (a.mem_cut.mp ht).1,T.generated_eval]
    rw [← hh] at hz
    exact hz

end Hilbert16.Flags.Layout.Moving

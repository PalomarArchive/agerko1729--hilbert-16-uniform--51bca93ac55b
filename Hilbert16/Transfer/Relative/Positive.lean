module

public import Hilbert16.Transfer.Relative.Works

@[expose] public section

/-! Analytic combinations with strictly positive first
shift. Their trees have zero child identically zero. -/

noncomputable section
namespace Hilbert16.Transfer.Catalogue

open Flags Generated Set
variable {n : ℕ} {i : Fin (n+1)} {Y I : Type} [Fintype I]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] (C : Catalogue i I)
  {J : Set Y} {V : Set (Point n Y)} {F G : Point n Y → ℂ} {a : Y → ℂ}

def Positive (J : Set Y) (V : Set (Point n Y)) (F : Point n Y → ℂ) :=
  ∃ (P : Type) (_ : Fintype P) (s : P → Exponent (i.val+1)) (H : P → Space Y I ℂ → ℂ),
    (∀ u,0 < Exponent.head (s u)) ∧ (∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0)) ∧
    ∀ x ∈ V, F x = ∑ u, word i (s u) x * H u (C.args x)

namespace Positive
variable {C}

lemma congr (h : C.Positive J V F) (he : EqOn F G V) : C.Positive J V G := by
  obtain ⟨P,_,s,H,hp,ha,hv⟩ := h
  exact ⟨P,inferInstance,s,H,hp,ha,fun _ hx => (he hx).symm.trans (hv _ hx)⟩

lemma zero : C.Positive J V (fun _ => 0) :=
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun u => u.elim,fun _ _ u => u.elim,by simp⟩

lemma monomial {v : Exponent (i.val+1)} (hp : 0 < Exponent.head v) (ha : AnalyticOnNhd ℂ a J) :
    C.Positive J V (fun x => word i v x*a x.2) :=
  ⟨Unit,inferInstance,fun _ => v,fun _ x => a x.1,fun _ => hp,
    fun y hy _ => (ha _ hy).comp analyticAt_fst,by simp [args]⟩

lemma add (h : C.Positive J V F) (h' : C.Positive J V G) : C.Positive J V (fun x => F x+G x) := by
  obtain ⟨P,_,s,H,hp,ha,hf⟩ := h
  obtain ⟨Q,_,t,K,hq,hb,hg⟩ := h'
  refine ⟨P ⊕ Q,inferInstance,Sum.elim s t,Sum.elim H K,?_,?_,?_⟩
  · rintro (u|u)
    · exact hp _
    exact hq _
  · rintro y hy (u|u)
    · exact ha y hy u
    exact hb y hy u
  intro x hx
  dsimp only
  rw [Fintype.sum_sum_type,hf _ hx,hg _ hx]
  rfl

lemma mul (h : C.Positive J V F) (h' : C.Plain J V G a) : C.Positive J V (fun x => F x*G x) := by
  obtain ⟨P,_,s,H,hp,ha,hf⟩ := h
  obtain ⟨K,hb,_,hg⟩ := h'
  refine ⟨P,inferInstance,s,fun u z => H u z * K z,hp,fun _ hy u => (ha _ hy u).mul (hb _ hy),?_⟩
  intro x hx
  dsimp only
  rw [hf _ hx,hg _ hx,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

lemma sum {κ : Type*} {s : Finset κ} {D : κ → Point n Y → ℂ}
    (h : ∀ k ∈ s, C.Positive J V (D k)) : C.Positive J V (fun x => ∑ k ∈ s, D k x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero (C := C) (J := J) (V := V)
  | @insert u s hu ih =>
    simp only [Finset.sum_insert hu]
    exact (h u (by simp)).add (ih fun k hk => h _ (by simp [hk]))

end Positive
end Hilbert16.Transfer.Catalogue

namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster (PhaseLimit)
open Cluster.Residue (Grid)
variable {t : Fin (n+1)}


open Moving
variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {q : ℕ} {hq : q ≤ n+1}
  {W Z : Point n Y → ℂ} {D E : Tree n Y q} {g : Y → ℂ}


lemma produces_positive (hr : (P.book i).Positive J (L.proper bg) W) :
    ∃ D, P.Works W D i.isLt ∧ D.Clean ∧ D.next 0=0 := by
  obtain ⟨C,_,s,H,hp,ha,hv⟩ := hr
  let Q := (P.book i).gen s
  let D := Tree.generated i.isLt Q H
  have he := P.works_read s ha hv
  have hd : ∀ t ∈ D.support.set, 0 < t := by
    rintro _ ⟨p,rfl⟩
    exact (hp p.1).trans_le (Q.level_le p)
  have hz : D.next 0=0 := he.legal.unroll.1 _ (fun h => lt_irrefl _ (hd _ h))
  refine ⟨D,he,⟨fun t ht => (hd t ht).le,?_⟩,hz⟩
  rw [hz]; exact Tree.clean_zero

end SmallSlope
end Hilbert16.Flags.Layout

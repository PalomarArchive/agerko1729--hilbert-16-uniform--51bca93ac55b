module

public import Hilbert16.Flags.RestrictTree

@[expose] public section

/-! Compact analytic feeds from convergence on the successive zero bands. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.Tree
open Flags Exponent
variable {n q : ℕ} {Y I : Type}

def centerValue : {q : ℕ} → Tree n Y q → Y → ℂ
  | 0,D => D.value
  | _+1,D => (D.next 0).centerValue

theorem center_array (D : Tree n Y q) : D.centerValue = D.array (0 : Exponent q).toList := by
  induction q with
  | zero => cases D; rfl
  | succ q ih => rw [← cons_zero,toList_cons,array_next,← ih]; rfl

@[simp] lemma center_zero : (0 : Tree n Y q).centerValue = 0 := by rw [center_array,zero_array]

lemma center_feed (D : I → Tree n Y q) (y : Y) : tipFeed D y = fun i => (D i).centerValue y := by
  induction q with
  | zero => rfl
  | succ q ih => exact ih _

theorem center_operation [Fintype I] [DecidableEq I] (D : I → Tree n Y q)
    (hd : ∀ i, (D i).Clean) (F : (I → ℂ) → ℂ) :
    (operation D hd F).centerValue = F ∘ tipFeed D := by
  induction q with
  | zero => rfl
  | succ q ih => rw [centerValue,operation_center]; exact ih _ _

end Hilbert16.Transfer.Tree

namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  (L : Layout f l n) {A B U p : ℝ} {Y I : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {S : Set (I → ℂ)} {F : (I → ℂ) → ℂ}

namespace Moving
variable {drift : Option ℝ} {L} (T : L.Moving m A B U p drift)

def Concentrates (ord : β × ℂ → Y) (K : Set Y) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h =>
    (∀ {k : Filter (β × ℂ)}, k ≤ T.points 0 (T.annulus (top h)) → ∀ y ∈ K, Tendsto ord k (𝓝 y) →
      Tendsto (T.eval ord D.root) k (𝓝 (D.centerValue y))) ∧
    Concentrates ord K (D.next 0) ((Nat.le_succ _).trans h)

variable {ord : β × ℂ → Y} {D : I → Tree n Y q} {h : q ≤ n+1}

omit [NormedSpace ℂ Y] in
lemma concentrates_zero (h : q ≤ n+1) : T.Concentrates ord K 0 h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun _ _ _ _ => ?_,ih _⟩
    rw [Tree.zero_root,eval_zero,Tree.center_zero]
    exact tendsto_const_nhds

theorem compact_of_concentrates [m.NeBot] [Fintype I] (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hl : ∀ i, (D i).Legal J) (hd : ∀ i, T.Concentrates ord K (D i) h)
    (ht : MapsTo (Tree.tipFeed D) J S) (hs : IsOpen S) : T.CompactFeed ord S D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,ih (fun i => (hl i).unroll.2 0) (fun i => (hd i).2) ht⟩
    let a := Tree.tipFeed D
    have ha : ContinuousOn a K := (Tree.analytic_tipFeed D hl).continuousOn.mono hk
    obtain ⟨V,hV,hK,hv⟩ := exists_compact_between (ho.compact.image_of_continuousOn ha) hs
      (image_subset_iff.mpr fun _ hy => ht (hk hy))
    refine ⟨V,hv,hV,?_⟩
    rw [eventually_iff,← le_principal_iff,le_iff_ultrafilter]
    intro u hu
    have hm := ((ho.higher (Fin.zero_le (top h))).mem.filter_mono (hu.trans (T.annulus_zone _ _)))
    obtain ⟨y,hy,ht⟩ := ho.compact.ultrafilter_le_nhds' (u.map ord) hm
    have he : Tendsto (fun x => Tree.feed D (T.point ord x)) (u : Filter (β × ℂ)) (𝓝 (Tree.tipFeed D y)) := by
      rw [Tree.center_feed]
      exact tendsto_pi_nhds.mpr (fun i => (hd i).1 hu y hy ht)
    exact le_principal_iff.mpr (he.eventually (mem_interior_iff_mem_nhds.mp (hK (mem_image_of_mem _ hy))))

omit [NormedSpace ℂ Y] in
theorem concentrates_operation [Fintype I] [DecidableEq I] (hc : ∀ i, (D i).Clean)
    (hd : ∀ i, T.Concentrates ord K (D i) h) (hF : ∀ y ∈ K, ContinuousAt F (Tree.tipFeed D y)) :
    T.Concentrates ord K (Tree.operation D hc F) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    constructor
    · intro k hk y hy ho
      rw [Tree.operation_root,Tree.center_operation]
      have he : Tendsto (fun x => Tree.feed D (T.point ord x)) k (𝓝 (Tree.tipFeed D y)) := by
        rw [Tree.center_feed]
        exact tendsto_pi_nhds.mpr (fun i => (hd i).1 hk y hy ho)
      exact (hF _ hy).tendsto.comp he
    rw [Tree.operation_center]
    exact ih _ (fun i => (hd i).2) hF

end Moving

def ConcentratesAll (A : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (D : Tree n Y q) (h : q ≤ n+1) : Prop :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → T.Concentrates ord K D h

variable {L} {D : I → Tree n Y q} {h : q ≤ n+1}

theorem ConcentratesAll.restrict {D : Tree n Y q} (hc : L.ConcentratesAll A bg J D h) (hk : K ⊆ J) :
    L.ConcentratesAll A bg K D h := by
  intro β m _ B U p T ord W hi
  exact hc T (hi.mono hk)

theorem ConcentratesAll.compact [Fintype I] (hc : ∀ i, L.ConcentratesAll A bg J (D i) h)
    (hl : ∀ i, (D i).Legal J) (ht : MapsTo (Tree.tipFeed D) J S) (hs : IsOpen S) :
    L.CompactAll A bg J S D h := by
  intro β m _ B U p T ord W hi
  exact T.compact_of_concentrates hi.subset hi.band hl (fun i => hc i T hi) ht hs

theorem ConcentratesAll.operation [Fintype I] [DecidableEq I]
    (hc : ∀ i, L.ConcentratesAll A bg J (D i) h) (hd : ∀ i, (D i).Clean)
    (hf : ∀ y ∈ J, ContinuousAt F (Tree.tipFeed D y)) :
    L.ConcentratesAll A bg J (Tree.operation D hd F) h := by
  intro β m _ B U p T ord W hi
  exact T.concentrates_operation hd (fun i => hc i T hi) (fun y hy => hf _ (hi.subset hy))

end Hilbert16.Flags.Layout

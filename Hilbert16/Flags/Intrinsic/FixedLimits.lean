module

public import Hilbert16.Flags.Intrinsic.RegisterFixed
public import Hilbert16.Flags.Intrinsic.DeckRows
public import Hilbert16.Flags.Intrinsic.IndividualDelay

@[expose] public section

/-! Delays on fixed rays disappear for observations depending only
on the point in the strip. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify

namespace Moving
variable {α β Y : Type} {l : Filter α} {f : Frame α} {n q k a : ℕ} {m : Filter β}
  {L : Layout f l n} {A B V p : ℝ} {r : Option ℝ} {T : L.Moving m A B V p r}
  {X : ℕ → β × ℂ → Point n Y} {W : Fin (n+1) → β × ℂ → ℂ} {b : q ≤ n+1}
  {c : ℂ} {U : Tree n Y q}

lemma CenterLimits.branch (h : T.CenterLimits X k c U b) (ha : a ≤ q) :
    T.CenterLimits X k c (U.centralBranch a) (ha.trans b) := by
  induction q with
  | zero =>
    have : a=0 := by omega
    subst a
    rwa [Tree.centralBranch_self]
  | succ q ih =>
    by_cases he : a=q+1
    · subst a;rwa [Tree.centralBranch_self]
    rw [Tree.centralBranch_step U (by omega)]
    exact ih h.2 (by omega)

lemma Excluded.branch (h : T.Excluded W X k U b) (ha : a ≤ q) :
    T.Excluded W X k (U.centralBranch a) (ha.trans b) := by
  induction q with
  | zero =>
    have : a=0 := by omega
    subst a
    rwa [Tree.centralBranch_self]
  | succ q ih =>
    by_cases he : a=q+1
    · subst a;rwa [Tree.centralBranch_self]
    rw [Tree.centralBranch_step U (by omega)]
    exact ih h.2 (by omega)

end Moving

namespace TestPath
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B V p : ℝ} {r : Option ℝ}

lemma fixed_flank (T : L.TestPath a b A B V p r) (i : Fin (n+1)) (k : ℕ) :
    map Prod.snd (T.moving.flank i 0) ≤ map Prod.snd (T.moving.flank i k) := by
  rintro S ⟨ε,he,hs⟩
  exact ⟨ε,he,T.individual_points k (T.moving.zone i 0)
    (show {z | T.margin i z < ε → z ∈ S} ∈ map Prod.snd (T.moving.points k (T.moving.zone i)) from hs)⟩

namespace FixedSet
variable (P : FixedSet L bg y) (U : Tree n (ι→ℂ) (n+1)) (J : Set (ι→ℂ)) (c : ℂ)

structure Complete : Prop where
  valid : P.T.moving.Traversal P.phases P.inputs J U
  side : P.T.moving.SidePhase P.phases
  edge : P.T.moving.EdgeError P.phases P.inputs 0 U le_rfl
  limit : Tendsto (fun x => U.centerValue (P.inputs 0 x).2) (P.T.moving.points 0 (P.T.moving.zone 0)) (𝓝 c)

variable {P U J c} (h : P.Complete U J c) (hc : U.Cleared J 0) (i : Fin (n+1))
include h hc

lemma Complete.active [l.NeBot] : (P.sight i).Reaches (U.centralBranch (i.val+1)).root c := by
  let V := U.centralBranch (i.val+1)
  let k := 2*U.trimCost
  have hv := (h.valid.active_centers hc h.side h.edge h.limit).branch i.isLt
  refine hv.1.mono fun δ ht S hs => ?_
  exact P.T.individual_active i k (show (V.root ∘ P.X (i.val+1)) ⁻¹' S ∈
    map Prod.snd (P.T.moving.points k (P.T.moving.active i δ)) from ht hs)

theorem Complete.flank :
    Tendsto ((U.centralBranch i.val).root ∘ P.inputs i.val) (P.T.moving.flank i 0) (𝓝 c) ∧
      ∀ t ∈ (U.centralBranch (i.val+1)).support.set,t < 0 → ∀ d,Expansion.Estimate
        (P.T.moving.flank i 0) (fun x => (P.phases i x).re)
        (Tree.crossingTerm (P.inputs i.val) (P.phases i) (U.centralBranch (i.val+1)) t) d := by
  let V := U.centralBranch (i.val+1)
  let k := 2*U.trimCost
  have hv := (h.valid.active_centers hc h.side h.edge h.limit).branch i.isLt
  have hn := (h.valid.exclude h.side hc).branch i.isLt
  obtain ⟨K,hK,ht⟩ := h.valid.ends
  have hz : Tendsto (fun x => V.centerValue (P.inputs 0 x).2) (P.T.moving.points 0 (P.T.moving.zone 0)) (𝓝 c) := by
    rw [show V.centerValue = U.centerValue from Tree.centralBranch_value _ i.isLt];exact h.limit
  have hu := hv.flank_child (hc.zero_branch i.isLt) (ht.mem.mono fun _ hw => hK hw) hz
  rw [Tree.centralBranch_next _ i.isLt] at hu
  constructor
  · intro S hs
    exact P.T.fixed_flank i k (show ((U.centralBranch i.val).root ∘ P.X i.val) ⁻¹' S ∈
      map Prod.snd (P.T.moving.flank i k) from hu hs)
  intro t ht hu d
  obtain ⟨C,hC⟩ := hn.1 t ht hu d
  exact ⟨C,P.T.fixed_flank i U.trimCost (show
    {z | ‖Tree.crossingTerm (P.X i.val) (P.W i) V t z‖ ≤ Real.exp (C-d*(P.W i z).re)} ∈
        map Prod.snd (P.T.moving.flank i U.trimCost) from hC)⟩

omit h in
theorem limits [l.NeBot] {S : Set (FixedSet L bg y)} (hP : ∀ P ∈ S,P.Complete U J c) :
    (register S).Limits U c := by
  constructor
  · rintro i _ _ ⟨P,hp,rfl⟩;exact (hP P hp).active hc i
  · rintro i _ _ ⟨P,hp,j,hj,rfl⟩
    have : j=i := Fin.ext hj
    subst j
    exact ((hP P hp).flank hc i).1.mono_left (P.T.moving.narrow_flank _ _)
  rintro i _ _ ⟨P,hp,j,hj,rfl⟩ t ht hu d
  have : j=i := Fin.ext hj
  subst j
  obtain ⟨C,hC⟩ := ((hP P hp).flank hc i).2 t ht hu d
  exact ⟨C,hC.filter_mono (P.T.moving.narrow_flank _ _)⟩

end FixedSet
end TestPath
end Hilbert16.Flags.Layout

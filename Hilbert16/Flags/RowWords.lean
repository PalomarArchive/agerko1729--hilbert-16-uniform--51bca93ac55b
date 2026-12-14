module

public import Hilbert16.Flags.RowIncrement

@[expose] public section

/-! A common strict gap for the actual increments of a finite family. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.Tree
open Flags TrialSegment
variable {n q : ℕ} {Y I : Type}

def Clean : {q : ℕ} → Tree n Y q → Prop
  | 0,D => D.values false = D.value
  | _+1,D => 0 ∈ lowerBounds D.support.set ∧ Clean (D.next 0)

variable (D : I → Tree n Y (q+1))

def gap (a : ℝ) := ∀ i, a ∈ lowerBounds (D i).increment.support.set

theorem exists_gap [Finite I] (hD : ∀ i, (D i).Clean) : ∃ a > 0, gap D a := by
  have hh : ∀ᶠ a : ℝ in 𝓝[>] 0, gap D a := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨δ,hδ,h⟩ := (D i).support.finite.gap
    filter_upwards [(eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds] with a ha t ht
    exact ha.trans (h t ht.1 (lt_of_le_of_ne ((hD i).1 ht.1) (Ne.symm ht.2)))
  exact (eventually_mem_nhdsWithin.and hh).exists

def mixed (V : Tree n Y q) : List I → Tree n Y (q+1)
  | [] => V.lift
  | i::w => (D i).increment.product (mixed V w)

theorem mixed_root (V : Tree n Y q) (w : List I) (x : Point n Y) :
    (mixed D V w).root x = V.root x * (w.map (fun i => (D i).increment.root x)).prod := by
  induction w with
  | nil => simp [mixed,lift,root]
  | cons i w ih => simp [mixed,ih,mul_left_comm]

theorem mixed_bound {a : ℝ} (h : gap D a) (V : Tree n Y q) (w : List I) :
    w.length * a ∈ lowerBounds (mixed D V w).support.set := by
  induction w with
  | nil => rintro _ rfl; simp
  | cons i w ih =>
    rintro t ⟨x,hx,y,hy,rfl⟩
    simpa [add_mul,add_comm] using add_le_add (h i hx) (ih hy)

variable (V : List I → Tree n Y q)

def terms (w : List I) := mixed D (V w) w

theorem terms_short [Fintype I] [DecidableEq I] {a : ℝ} (h : gap D a) (ha : 0 < a)
    {N : ℕ} {d : ℝ} (hd : d < N*a) {w : List I} {s : ℝ} (hs : s ∈ (terms D V w).support.set)
    (he : s ≤ d) : w ∈ short I N := by
  have hu : (w.length:ℝ)*a < N*a := ((mixed_bound D h _ w hs).trans he).trans_lt hd
  exact mem_short.mpr (Nat.cast_lt.mp (lt_of_mul_lt_mul_right hu ha.le))

theorem local_terms [Fintype I] (hD : ∀ i, (D i).Clean) : Local (terms D V) := by
  classical
  obtain ⟨a,ha,h⟩ := exists_gap D hD
  refine ⟨fun d => ?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (d/a)
  exact (short I N).finite_toSet.subset (by
    rintro w ⟨s,hs,he⟩
    exact terms_short D V h ha ((div_lt_iff₀ ha).mp hN) hs he)

theorem legal_mixed [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {C : Tree n Y q}
    (hd : ∀ i, (D i).Legal J) (hC : C.Legal J) (w : List I) : (mixed D C w).Legal J := by
  induction w with
  | nil => exact hC.lift
  | cons i _ ih => exact (hd i).increment.product ih

end Hilbert16.Transfer.Tree

namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α β : Type*} {l : Filter α} {m : Filter β} [m.NeBot] {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {Y I : Type} {ord : β × ℂ → Y} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J K : Set Y}
  {h : q+1 ≤ n+1} {D : I → Tree n Y (q+1)}

theorem Rows.mixed {C : Tree n Y q} (hd : ∀ i, T.Rows J ord (D i) h)
    (hC : C.Legal J) (hc : T.Fits ord C ((Nat.le_succ _).trans h))
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (w : List I) : T.Rows J ord (Tree.mixed D C w) h := by
  induction w with
  | nil => exact Rows.lift hC hc hk ho
  | cons i _ ih => exact ((hd i).increment hk ho).product ih hk ho

omit [m.NeBot] in
theorem Rows.gap {C : Tree n Y (q+1)} (hd : T.Rows J ord C h)
    {a d ε : ℝ} (ha : a ∈ lowerBounds C.support.set) (hb : d < a) (he : ε ∈ Ioc (0:ℝ) 1) :
    Expansion.Estimate (T.points 0 (T.collar (top h) ε)) (T.re (top h)) (T.eval ord C.root) d := by
  have hz : C.support.cut d = ∅ := by
    ext u
    simp only [Support.mem_cut,Finset.notMem_empty,iff_false]
    exact fun h => hb.not_ge ((ha h.1).trans h.2)
  simpa [hz,partialSum] using hd.cut d ε he

end Hilbert16.Flags.Layout.Moving

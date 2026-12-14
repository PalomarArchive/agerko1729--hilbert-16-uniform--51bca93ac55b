module

public import Hilbert16.Transfer.Tree.Collect

@[expose] public section

/-! A parent with children indexed by locally finite
frequencies. Only frequencies below the current cutoff
contribute to its partial sum. -/

noncomputable section
namespace Hilbert16.Transfer

open Filter Set Topology Flags
variable {n q : ℕ} {Y : Type}

structure Index (I : Type*) where
  rate : I → ℝ
  injective : Function.Injective rate
  finite : ∀ d, {i | rate i ≤ d}.Finite

namespace Index
open scoped Classical
variable {I : Type*} (a : Index I) (F : I → Tree n Y q)

def cut (d : ℝ) := (a.finite d).toFinset

@[simp] lemma mem_cut (d i) : i ∈ a.cut d ↔ a.rate i ≤ d := Set.Finite.mem_toFinset _

def support : Support where
  set := range a.rate
  finite d := ((a.finite d).image a.rate).subset (by
    rintro _ ⟨⟨i,rfl⟩,h⟩; exact ⟨_,h,rfl⟩)

lemma support_cut (d) : a.support.cut d = (a.cut d).image a.rate := by
  ext u
  simp only [Support.mem_cut,support,mem_range,Finset.mem_image,mem_cut]
  aesop

def next (t : ℝ) := if h : t ∈ range a.rate then F h.choose else 0

@[simp] lemma next_rate (u : I) : a.next F (a.rate u) = F u := by
  have hu := mem_range_self (f := a.rate) u
  rw [next,dite_eq_left hu,a.injective hu.choose_spec]

def node (V : Point n Y → ℂ) : Tree n Y (q+1) := .step V a.support (a.next F)

lemma node_legal [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {V : Point n Y → ℂ}
    (h : ∀ i, (F i).Legal J) : (a.node F V).Legal J := by
  refine ⟨fun _ ht => dite_eq_right ht,fun t => ?_⟩
  unfold next
  split
  · exact h _
  exact Tree.legal_zero _

def single (s : ℝ) : Index Unit :=
  ⟨fun _ => s,fun _ _ _ => Subsingleton.elim _ _,fun _ => Set.toFinite _⟩

def actions {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) : Index ℕ where
  rate := Layout.Moving.frequency γ ρ
  injective := (Layout.Moving.frequency_strict hγ hρ).injective
  finite d := by
    have ht := (tendsto_natCast_atTop_atTop.atTop_mul_const hγ).atTop_mul_const hρ
    obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually_gt_atTop d)
    exact (finite_Iio M).subset fun j hj => lt_of_not_ge fun h => (hM _ h).not_ge hj

end Index
end Hilbert16.Transfer

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


open Transfer
variable {q : ℕ} {Y : Type} {ord : β × ℂ → Y} {S : Support}
  {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {hq : q+1 ≤ n+1}

variable {I : Type*} (a : Transfer.Index I) (D : I → Tree n Y q)

lemma partialSum_index (d : ℝ) : T.partialSum ord i (a.support.cut d) (a.next D) =
    ∑ u ∈ a.cut d, Expansion.weight (T.Z i) (-(a.rate u)) * T.eval ord (D u).root := by
  unfold partialSum
  rw [a.support_cut,Finset.sum_image a.injective.injOn]
  simp only [Index.next_rate]

variable [m.NeBot]

lemma lower_subexp (hj : j < i) (he : ε ∈ Ioc (0:ℝ) 1)
    (hg : T.Growth j 0 (T.zone j) G) : Expansion.Subexponential (T.points 0 (T.collar i ε)) (T.re i) G := by
  obtain ⟨C,hC,K,_,hg⟩ := hg
  intro c hc
  have hw : ε/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos he.1,by linarith [he.2]⟩
  let δ := c/(C+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : C*δ ≤ c := by unfold δ; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
  have ht := (T.core_order hj hw hd 0).filter_mono (T.collar_core i 0 he)
  have hs := T.collar_zone i 0 he
  refine ⟨K,?_⟩
  filter_upwards [hg.filter_mono (hs.trans (T.zone_le hj.le 0)),ht,
    ((T.re_large i 0).eventually_ge_atTop 0).filter_mono hs] with x hg ht hv
  refine hg.trans (Real.exp_le_exp.mpr ?_)
  unfold re at hv ⊢
  linarith only [mul_le_mul_of_nonneg_left ht hC,mul_le_mul_of_nonneg_right hδ hv]

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J K : Set Y}

lemma child_subexp {D : Tree n Y q} (hf : T.Fits ord D ((Nat.le_succ q).trans hq)) (hl : D.Legal J)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (he : ε ∈ Ioc (0:ℝ) 1) :
    Expansion.Subexponential (T.points 0 (T.collar (top hq) ε)) (T.re (top hq)) (T.eval ord D.root) := by
  cases q with
  | zero =>
    cases D with
    | pair F =>
      have hc (σ) : ContinuousOn (fun y => ‖F σ y‖) K := fun y hy => (hl σ _ (hk hy)).continuousAt.norm.continuousWithinAt
      choose b hb using fun σ => (ho.compact.image_of_continuousOn (hc σ)).bddAbove
      have hC (σ) (y : Y) (hy : y ∈ K) : ‖F σ y‖ ≤ max (b false) (b true) :=
        (hb σ (mem_image_of_mem _ hy)).trans (by cases σ <;> simp)
      have hs := T.collar_zone 0 0 he
      exact .bounded ((ho.mem.filter_mono hs).mono fun _ hx => hC _ _ hx)
        (((T.re_large 0 0).eventually_ge_atTop 0).filter_mono hs)
  | succ q => exact hf.row.pole.growth.lower (Nat.lt_succ_self q) he (T.child_annulus _ _ he)

end Hilbert16.Flags.Layout.Moving

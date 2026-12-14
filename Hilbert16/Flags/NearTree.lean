module

public import Hilbert16.Flags.NearBudget

@[expose] public section

/-! A common finite starting shift in the weak transitions
still gives individual all-orders identities on every test. -/

noncomputable section
namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology Gluing
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) (k : ℕ) {i : Fin (n+1)} {F : ℂ → ℂ}

lemma Regular.delayed {D : L.TestPath a b A B U p drift} {O : Set ℂ} {G : ℂ → ℂ} (h : D.Regular i O G) :
    (D.moving.delay k).Regular i 0 (fun _ => O) (G ∘ Prod.snd) := by
  let T := D.moving
  have hl := T.delay_le k 0 (fun _ => O)
  have hr := h.moving
  obtain ⟨C,hC,K,hK,hg⟩ := hr.growth
  obtain ⟨ε,he,r,hr',hc⟩ := hr.costs
  exact ⟨hr.smooth.filter_mono hl,⟨C,hC,K,hK,hg.filter_mono hl⟩,ε,he,r,hr',hc.filter_mono hl⟩

theorem patchable_delayed (h : (D.moving.delay k).Patchable i (F ∘ Prod.snd)) : D.Patchable i F := by
  refine ⟨?_,?_⟩
  · filter_upwards [h.growth 0] with ε he c hc
    obtain ⟨K,hK⟩ := he c hc
    obtain ⟨x,hx⟩ := ((D.moving.delay k).fixed hK).exists
    exact ⟨K,hx⟩
  filter_upwards [h.extend] with ε hf G he hg hs
  obtain ⟨c,hc,K,hs⟩ := hs
  have ht := hf he (hg.delayed k) ⟨c,hc,K,(D.moving_lift hs).filter_mono (D.moving.delay_le _ _ _)⟩
  obtain ⟨x,hx⟩ := ht.fixed.exists
  exact hx

open Transfer
variable {q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {ord : ℂ → Y}
  {S : Support} {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {hq : q+1 ≤ n+1}
  {J K : Set Y} {R : Bands (J → ℂ)} {w : List ℝ}

lemma raw_budget_near (hm : (D.moving.delay k).Match (fun x => ord x.2) (fun _ => R) w (.step V S H))
    (hl : Tree.Legal J (.step V S H)) (hf : (D.moving.delay k).NearFits (fun x => ord x.2) (.step V S H) hq)
    (hk : K ⊆ J) (ho : (D.moving.delay k).OnBand (fun x => ord x.2) K 0) (t : ℝ) :
    D.RawBudget R (top hq) w t (t+1) (Tree.budget S t) := by
  let T := D.moving.delay k
  let i := top hq
  let I := Tree.budget S t
  refine ⟨Finset.mem_insert_self _ _,lt_add_one _,?_,fun s _ => ?_⟩
  · filter_upwards [hf.extract hl.1 (lt_add_one t).le] with ε hs
    rw [← hm.remainder] at hs
    obtain ⟨C,hC⟩ := hs
    obtain ⟨u,hu⟩ := (T.fixed hC).exists
    refine ⟨C,?_⟩
    filter_upwards [hu] with z hz
    simp only [Expansion.Collars.remainder,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply] at hz ⊢
    exact hz
  refine ⟨fun hi => ?_,fun hi => ?_,fun hi hz => ?_⟩
  · have ht := Moving.NearFits.incoming (hf.2.1 s) hi
    rw [Tree.next,← hm.child] at ht
    exact ⟨hm.valid 0 [s],D.patchable_delayed k ht⟩
  · have hu : q = 0 := congrArg Fin.val hi
    subst q
    filter_upwards [(hm.next s).bounded (hl.2 s) hk ho] with ε he
    obtain ⟨C,hC⟩ := he
    obtain ⟨u,hu⟩ := (T.fixed hC).exists
    exact ⟨C,hu⟩
  have hu : q = 0 := congrArg Fin.val hi
  subst q
  have ht : ∀ y ∈ J, ∀ σ,(H s).sideArray σ [] y = 0 := by
    intro y hy
    have he := hm.array 0 [s] ⟨y,hy⟩
    rw [hz] at he
    exact Tree.marked_eq_zero.mp he.symm
  filter_upwards [(hm.next s).terminal_zero hk ho ht] with ε he
  obtain ⟨u,hu⟩ := (T.fixed he).exists
  exact hu

theorem expands_near {F : Tree n Y (n+1)} (hl : F.Legal J)
    (hf : (D.moving.delay k).NearFits (fun x => ord x.2) F le_rfl) (hk : K ⊆ J)
    (ho : (D.moving.delay k).OnBand (fun x => ord x.2) K 0) : D.Expands (D.treeBands ord J F) := by
  have hm := (D.moving.delay k).match_bands F J (fun x => ord x.2)
  intro i w hw _ _ t _
  obtain ⟨Q,hq,hm,hl,hf⟩ := hm.locate_near hl hf w (b := i.val+1) (by omega)
  cases Q with
  | step V S H =>
    refine ⟨t,t+1,Tree.budget S t,le_rfl,?_⟩
    exact D.raw_budget_near k hm hl hf hk ho t

end Hilbert16.Flags.Layout.TestPath

namespace Hilbert16.Flags.Layout
open Set Filter Topology Transfer
variable {α : Type*} {l : Filter α} {f : Frame α} {n q : ℕ} (L : Layout f l n)
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

def NearAll (k : ℕ) (A : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (D : Tree n Y q) (h : q ≤ n+1) : Prop :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → (T.delay k).NearFits ord D h

structure NearTree (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (D : Tree n Y q) (h : q ≤ n+1) : Prop where
  legal : D.Legal J
  fits : ∃ k, ∀ᶠ A in atTop, L.NearAll k A bg J D h

variable {L} {β : Type} {m : Filter β} {k : ℕ} {A B U p : ℝ} {T : L.Moving m A B U p}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {D : Tree n Y q} {h : q ≤ n+1} {ord : β × ℂ → Y}

lemma NearAll.later (hd : L.NearAll k A bg J D h) {s : ℕ} (hk : k ≤ s) : L.NearAll s A bg J D h := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  intro β m _ B U p T ord K hi
  rw [← T.delay_delay]
  exact (hd T hi).delay _

theorem Certified.near (hd : L.Certified bg J D h) : L.NearTree bg J D h := by
  refine ⟨hd.legal,0,?_⟩
  filter_upwards [hd.fits] with A ha β m _ B U p T ord K hi
  rw [Moving.delay_zero]
  exact (ha T hi).near

theorem NearAll.expands {D : Tree n Y (n+1)} (hf : L.NearAll k A bg J D le_rfl) (hl : D.Legal J)
    (hi : T.Inputs bg J K ord) : T.Expands (T.bands ord J D) := by
  filter_upwards [hi.fixed] with x hx
  exact (T.D x).expands_near k hl (hf _ hx) hi.subset (hx.delay k).band

end Hilbert16.Flags.Layout

module

public import Hilbert16.Transfer.Tree.Match
public import Hilbert16.Realization.Moving.Zero

@[expose] public section

/-! All-orders individual expansion. The cutoff of a
zero tree can be arbitrarily large after the test is fixed. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}


open Transfer
variable {q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {ord : ℂ → Y}
  {S : Support} {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {hq : q+1 ≤ n+1}
  {J K : Set Y} {R : Bands (J → ℂ)} {w : List ℝ}

def treeBands (ord : ℂ → Y) (J : Set Y) (F : Tree n Y (n+1)) :=
  F.bands J (fun z => (fun i => D.Z i z,ord z))

lemma raw_budget (hm : D.moving.Match (fun x => ord x.2) (fun _ => R) w (.step V S H))
    (hl : Tree.Legal J (.step V S H)) (hf : D.moving.Fits (fun x => ord x.2) (.step V S H) hq)
    (hk : K ⊆ J) (ho : D.moving.OnBand (fun x => ord x.2) K 0) (t : ℝ) :
    D.RawBudget R (top hq) w t (t+1) (Tree.budget S t) := by
  let T := D.moving
  let i := top hq
  let I := Tree.budget S t
  refine ⟨Finset.mem_insert_self _ _,lt_add_one _,?_,fun s _ => ?_⟩
  · filter_upwards [Moving.tiny] with ε he
    have hs := hf.extract hl.1 (lt_add_one t).le he
    rw [← hm.remainder] at hs
    obtain ⟨C,hC⟩ := hs
    obtain ⟨u,hu⟩ := (T.fixed hC).exists
    refine ⟨C,?_⟩
    filter_upwards [hu] with z hz
    simp only [Expansion.Collars.remainder,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply] at hz ⊢
    exact hz
  refine ⟨fun hi => ?_,fun hi => ?_,fun hi hz => ?_⟩
  · have ht := Moving.Fits.rim (hf.2.1 s) hi
    rw [← hm.child] at ht
    exact ⟨hm.valid 0 [s],D.outer_poles hi ht.growth,.of_forall fun _ _ he hg hs => patch_poles hi he hg ht hs⟩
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

theorem tree_expands {F : Tree n Y (n+1)} (hl : F.Legal J)
    (hf : D.moving.Fits (fun x => ord x.2) F le_rfl) (hk : K ⊆ J)
    (ho : D.moving.OnBand (fun x => ord x.2) K 0) : D.Expands (D.treeBands ord J F) := by
  have hm := D.moving.match_bands F J (fun x => ord x.2)
  intro i w hw _ _ t _
  obtain ⟨Q,hq,hm,hl,hf⟩ := hm.locate hl hf w (b := i.val+1) (by omega)
  cases Q with
  | step V S H =>
    refine ⟨t,t+1,Tree.budget S t,le_rfl,?_⟩
    exact D.raw_budget hm hl hf hk ho t

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem tree_regular {F : Tree n Y (n+1)} (hf : D.moving.Fits (fun x => ord x.2) F le_rfl) :
    D.Regular (Fin.last n) (D.zone (Fin.last n)) ((D.treeBands ord J F).band []) := by
  obtain ⟨u,hu⟩ := hf.regular.fixed.exists
  simp only [treeBands,Tree.bands,Tree.rows]
  exact hu

end Hilbert16.Flags.Layout.TestPath

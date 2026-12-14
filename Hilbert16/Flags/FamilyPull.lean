module

public import Hilbert16.Flags.FamilyAtoms

@[expose] public section

/-! Analytic reparametrization of the ordinary variables of a transfer family. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
variable {n q : ℕ} {X Y : Type} (g : X → Y)

def mapOrd {q : ℕ} : Tree n Y q → Tree n X q
  | .pair f => .pair (fun σ => f σ ∘ g)
  | .step V I H => .step (V ∘ Prod.map id g) I fun t => mapOrd (H t)

lemma mapOrd_root (D : Tree n Y q) : (mapOrd g D).root = D.root ∘ Prod.map id g := by cases D <;> rfl

lemma mapOrd_center (D : Tree n Y q) : (mapOrd g D).centerValue = D.centerValue ∘ g := by
  induction D with
  | pair => rfl
  | step _ _ _ ih => exact ih 0

@[simp] lemma mapOrd_zero : mapOrd g (0 : Tree n Y q) = 0 := by
  induction q with
  | zero => rfl
  | succ q ih => rw [zero_step,mapOrd,ih]; rfl

variable {D : Tree n Y q}
lemma Clean.mapOrd (h : D.Clean) : (mapOrd g D).Clean := by
  induction D with
  | pair => exact funext fun x => congrFun h (g x)
  | step _ _ _ ih => exact ⟨h.1,ih 0 h.2⟩

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup X] [NormedSpace ℂ X]
  {g} {J : Set X} {K : Set Y}

lemma Legal.mapOrd (h : D.Legal K) (hg : AnalyticOnNhd ℂ g J) (hm : MapsTo g J K) :
    (D.mapOrd g).Legal J := by
  induction D with
  | pair => exact fun σ _ hx => (h σ _ (hm hx)).comp (hg _ hx)
  | step V S H ih =>
    refine ⟨?_,fun t => ih t (h.2 t)⟩
    intro t ht
    change Tree.mapOrd g (H t) = 0
    rw [h.1 t ht,mapOrd_zero]

end Hilbert16.Transfer.Tree

namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {β X Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {ord : β × ℂ → X} {D : Tree n Y q} {h : q ≤ n+1} {g : X → Y}

namespace Moving
variable (T : L.Moving m A B U p)

lemma eval_mapOrd : T.eval ord (Tree.mapOrd g D).root = T.eval (g ∘ ord) D.root := by
  rw [Tree.mapOrd_root]; rfl

lemma fits_mapOrd (hf : T.Fits (g ∘ ord) D h) : T.Fits ord (Tree.mapOrd g D) h := by
  induction D with
  | pair => trivial
  | step V I H ih =>
    refine ⟨hf.1,fun t => ih t (hf.2.1 t),fun d ε he => ?_⟩
    simp only [partialSum,eval_mapOrd]
    exact hf.2.2 d ε he

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup X] [NormedSpace ℂ X]
  {bg : Fin (n+1) → Y → ℂ} {J W : Set X} {K : Set Y}

lemma Inputs.compose {T : L.Moving m A B U p} (h : T.Inputs (fun i => bg i ∘ g) J W ord)
    (hg : AnalyticOnNhd ℂ g J) (hm : MapsTo g J K) : T.Inputs bg K (g '' W) (g ∘ ord) := by
  refine ⟨image_subset_iff.mpr (fun _ hx => hm (h.subset hx)),
    ⟨h.band.compact.image_of_continuousOn (hg.continuousOn.mono h.subset),
      h.band.mem.mono (fun _ hx => mem_image_of_mem _ hx),?_⟩,h.background,h.control⟩
  filter_upwards [h.band.mem,h.band.hol] with x hx ho
  exact (hg _ (h.subset hx)).comp_of_eq ho rfl

lemma concentrates_mapOrd (hg : AnalyticOnNhd ℂ g W) (hc : T.Concentrates (g ∘ ord) (g '' W) D h) :
    T.Concentrates ord W (Tree.mapOrd g D) h := by
  induction D with
  | pair => trivial
  | step V I H ih =>
    refine ⟨?_,ih 0 hc.2⟩
    intro k hk y hy ho
    rw [eval_mapOrd,Tree.mapOrd_center]
    exact hc.1 hk _ (mem_image_of_mem _ hy) ((hg _ hy).continuousAt.tendsto.comp ho)

variable [NormedSpace ℝ X] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y]
  [CompleteSpace Y] [m.NeBot]

lemma joint_mapOrd (ho : T.OnBand ord W 0) (hg : AnalyticOnNhd ℂ g W)
    (hc : T.JointRows (g ∘ ord) D h) : T.JointRows ord (Tree.mapOrd g D) h := by
  induction D with
  | pair => trivial
  | step V I H ih =>
    refine ⟨?_,fun t => ih t (hc.2 t)⟩
    filter_upwards [(ho.higher (Fin.zero_le (top h))).mem.filter_mono (T.annulus_zone _ _),hc.1] with x hx hc
    have ha : AnalyticAt ℂ (fun w : ℂ × X => (w.1,g w.2)) (x.2,ord x) :=
      analyticAt_fst.prod ((hg _ hx).comp_of_eq analyticAt_snd rfl)
    exact ContDiffAt.comp (f := fun w : ℂ × X => (w.1,g w.2)) (x.2,ord x) hc ha.restrictScalars.contDiffAt

end Moving

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedSpace ℝ X] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set X} {K : Set Y} {D : Tree n Y (n+1)}

theorem Family.mapOrd (h : L.Family bg K D) (hg : AnalyticOnNhd ℂ g J) (hm : MapsTo g J K) :
    L.Family (fun i => bg i ∘ g) J (Tree.mapOrd g D) := by
  refine ⟨⟨h.tree.legal.mapOrd hg hm,?_⟩,h.clean.mapOrd g,?_,?_,?_⟩
  · filter_upwards [h.tree.fits] with A hf
    intro β m _ B U p T ord W hi
    exact T.fits_mapOrd (hf _ (hi.compose hg hm))
  · filter_upwards [h.concentrates] with A hc
    intro β m _ B U p T ord W hi
    exact T.concentrates_mapOrd (hg.mono hi.subset) (hc _ (hi.compose hg hm))
  · filter_upwards [h.joint] with A hj
    intro β m _ B U p T ord W hi
    exact T.joint_mapOrd hi.band (hg.mono hi.subset) (hj _ (hi.compose hg hm))
  filter_upwards [h.outer] with A ho
  intro β m _ B U p T ord W hi
  rw [Tree.mapOrd_root]
  filter_upwards [(hi.band.higher (Fin.zero_le (Fin.last n))).mem,ho _ (hi.compose hg hm)] with x hx hc
  exact hc.comp_of_eq (analyticAt_fst.prod ((hg _ (hi.subset hx)).comp_of_eq analyticAt_snd rfl)) rfl

end Hilbert16.Flags.Layout

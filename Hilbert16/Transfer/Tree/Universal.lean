module

public import Hilbert16.Transfer.Tree.Fixed
public import Hilbert16.Transfer.Tree.Leaf
public import Hilbert16.Transfer.Tree.Generated

@[expose] public section

/-! Uniform descriptions use one tree and one side buffer on all
compatible tests. This includes the test read individually with a
receding starting point, as required for zero subtrees. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}


lemma moving_far {O : Set ℂ} {P : ℂ → Prop} (hp : ∀ᶠ z in far O, P z) :
    ∀ᶠ x in D.moving.points 0 (fun _ => O), P x.2 := by
  obtain ⟨u,h⟩ := eventually_far.mp hp
  refine D.moving.every.mpr ?_
  filter_upwards [eventually_ge_atTop u] with v hv z hz hu
  exact h _ hz (hv.trans ((le_max_right _ _).trans ((D.moving.stage_start 0 _).trans hu)))

end Hilbert16.Flags.Layout.TestPath

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
variable {ord : β × ℂ → Y}

structure Inputs (bg : Fin (n+1) → Y → ℂ) (J K : Set Y) (ord : β × ℂ → Y) : Prop where
  subset : K ⊆ J
  band : T.OnBand ord K 0
  background : ∀ᶠ x in T.points 0 (T.zone 0), ∀ j, L.dep j → bg j (ord x) = T.b x.1 j x.2
  control : ∃ M : ℝ, ∀ᶠ x in m, L.Holo B M (T.b x)

lemma Inputs.fixed {T : L.Moving m A B U p drift} (h : T.Inputs bg J K ord) :
    ∀ᶠ x in m, (T.D x).moving.Inputs bg J K (fun u => ord (x,u.2)) := by
  obtain ⟨M,hM⟩ := h.control
  filter_upwards [T.fixed h.band.mem,T.fixed h.band.hol,T.fixed h.background,hM] with x ho hv hb hM
  let D := T.D x
  exact ⟨h.subset,⟨h.band.compact,D.moving_far ho,D.moving_far hv⟩,D.moving_far hb,
    M,Eventually.of_forall fun _ => hM⟩

end Hilbert16.Flags.Layout.Moving

namespace Hilbert16.Flags.Layout

open Set Filter Topology Transfer
variable {α : Type*} {l : Filter α} {f : Frame α} {n q : ℕ} (L : Layout f l n)
  {A B U p : ℝ} {h : q ≤ n+1}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}

def FitsAll (A : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (D : Tree n Y q) (h : q ≤ n+1) : Prop :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → T.Fits ord D h

structure Certified (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (D : Tree n Y q) (h : q ≤ n+1) : Prop where
  legal : D.Legal J
  fits : ∀ᶠ A in atTop, L.FitsAll A bg J D h

theorem certified_generated {I P : Type} [Fintype P] [Fintype I] (a : Generated.Generators q P I)
    {F : P → Generated.Space Y I ℂ → ℂ} (hf : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (F u) (y,0)) :
    L.Certified bg J (Tree.generated h a F) h := by
  refine ⟨Tree.generated_legal h a hf,?_⟩
  have hb := eventually_all.mpr fun j => eventually_buffers (extend h (a.step j))
  filter_upwards [hb,eventually_gt_atTop (0:ℝ)] with A hb hA
  intro β m _ B U p T ord K hK
  exact T.fits_generated h a hA hb hK.band (fun _ hy => hf _ (hK.subset hy))

variable {L} {β : Type} {m : Filter β} {T : L.Moving m A B U p}
  {D : Tree n Y (n+1)} {ord : β × ℂ → Y}

theorem FitsAll.expands (hf : L.FitsAll A bg J D le_rfl) (hl : D.Legal J)
    (hi : T.Inputs bg J K ord) : T.Expands (T.bands ord J D) := by
  filter_upwards [hi.fixed] with x hx
  exact (T.D x).tree_expands hl (hf _ hx) hi.subset hx.band

end Hilbert16.Flags.Layout

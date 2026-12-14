module

public import Hilbert16.Transfer.Relative.Step

@[expose] public section

/-! Joining recursively supported rows, including across scales
where the transition is smaller than every exponential. -/

noncomputable section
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

variable {o : Prop} {s : ℝ}


variable {κ : Type} (N : Transfer.Index κ) (H : κ → Point n Y → ℂ)

def Releases (i : Fin (n+1)) (W : Point n Y → ℂ) :=
  ∀ d : ℝ, ∃ s : Finset κ, N.cut d ⊆ s ∧
  ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → P.SafeBook A →
    ∀ {edge : Filter (β × ℂ)}, T.Border i edge →
      Expansion.Estimate edge (T.re i)
        (T.eval ord W - ∑ u ∈ s, Expansion.weight (T.Z i) (-(N.rate u)) * T.eval ord (H u)) d

def Flat (i : Fin (n+1)) (W Z : Point n Y → ℂ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → P.SafeBook A →
    ∀ {edge : Filter (β × ℂ)}, T.Border i edge → ∀ d : ℝ, Expansion.Estimate edge (T.re i)
      (T.eval ord W - T.eval ord Z) d

variable {P N H}

omit [IsScalarTower ℝ ℂ Y] in
lemma supports_index (hw : P.FreeRow i W) (k : κ) (he : N.rate k = 0) (hp : ∀ j, 0 ≤ N.rate j)
    (hr : P.Valid i W) (hl : o → P.Converges i W g) (hf : P.Releases N H i W)
    (hc : ∀ j, P.Supports (H j) i.isLt.le (j=k ∧ o) g) : P.Supports W i.isLt o g := by
  choose D hD hd using hc
  let E := N.node D W
  have h₀ : E.next 0=D k := by
    change N.next D 0=D k
    rw [← he,Index.next_rate]
  refine ⟨E,⟨fun _ _ => rfl,N.node_legal _ (fun j => (hD j).legal),?_,hr.parent,
    fun M hs => FreezingOnTree.index N (hw M hs) (fun j => (hD j).freezing M hs),?_,?_⟩,?_⟩
  · refine SideTree.index N ?_ (fun j => (hD j).side)
    intro K hk hc
    refine SideFit.index_surplus N D (fun j => (hD j).parent i.isLt _ hk hc) fun d => ?_
    obtain ⟨s,hb,ha⟩ := hf (d+1)
    refine ⟨s,fun j hj => hb ((N.mem_cut _ _).mpr (((N.mem_cut _ _).mp hj).trans (lt_add_one _).le)),?_⟩
    refine side_surplus (lt_add_one d) ?_
    filter_upwards [P.safeBook] with A hs β m _ B U p T ord V h
    have hh := T.flank_border i 0
    refine (ha T (h.mono hk) hs hh).mono ?_
    filter_upwards [h.proper.filter_mono (hh.zone.trans (T.zone_le (Fin.zero_le i) 0))] with x hx
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,eval,(hD _).value hx]
    exact le_rfl
  · intro A hs β m _ B U p T ord K h
    refine T.fits_index_row N D h.band h.subset (fun j => (hD j).legal)
      (fun j => (hD j).fits _ hs T h) (hr T h hs).1 ?_
    intro d ε hε
    obtain ⟨s,hb,ha⟩ := hf d
    refine ⟨s,hb,(ha T h hs (T.collar_border i hε)).mono ?_⟩
    filter_upwards [h.proper.filter_mono ((T.collar_zone i 0 hε).trans (T.zone_le (Fin.zero_le i) 0))] with x hx
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,eval,(hD _).value hx]; exact le_rfl
  · intro A hs β m _ B U p T ord K h
    refine ⟨(hr T h hs).2.1,fun t => ?_⟩
    change T.JointRows ord (N.next D t) _
    unfold Index.next
    split
    · exact (hD _).joint A hs T h
    exact T.joint_zero _
  intro ho
  have hh : P.Centered (E.next 0) i.isLt.le g := h₀.symm ▸ hd k ⟨rfl,ho⟩
  refine hh.step ⟨?_,hh.clean⟩ (hl ho)
  rintro t ⟨v,rfl⟩; exact hp v

omit [IsScalarTower ℝ ℂ Y] in
lemma supports_flat (hw : P.FreeRow i W) (hr : P.Valid i W) (hl : o → P.Converges i W g) (hf : P.Flat i W Z)
    (hc : P.Supports Z i.isLt.le o g) : P.Supports W i.isLt o g := by
  refine supports_index hw (N := Index.single 0) (H := fun _ => Z) () rfl (fun _ => le_rfl)
    hr hl ?_ (fun _ => hc.imp And.right)
  intro d
  refine ⟨Finset.univ,Finset.subset_univ _,?_⟩
  intro β m _ A B U p T ord K h hs edge he
  refine (hf T h hs he d).mono (.of_forall fun x => ?_)
  simp [Expansion.weight,Index.single]

omit [IsScalarTower ℝ ℂ Y] in
lemma supports_lift (hw : P.FreeRow i W) (hr : P.Valid i W) (hl : o → P.Converges i W g)
    (hc : P.Supports W i.isLt.le o g) : P.Supports W i.isLt o g := by
  refine supports_flat hw hr hl ?_ hc
  intro β m _ A B U p T ord K h hs ε he d
  exact ⟨0,.of_forall fun _ => by rw [sub_self,Pi.zero_apply,norm_zero]; positivity⟩

omit [IsScalarTower ℝ ℂ Y] in
lemma Supports.change {o' : Prop} {g' : Y → ℂ} (h : P.Supports W hq o g)
    (ho : o' → o) (he : o' → g=g') : P.Supports W hq o' g' :=
  ⟨_,h.choose_spec.1,fun hh => (he hh) ▸ h.choose_spec.2 (ho hh)⟩

end SmallSlope
end Hilbert16.Flags.Layout

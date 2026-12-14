module

public import Hilbert16.Flags.Freezing.Splice
public import Hilbert16.Interior.SectorTerms
public import Hilbert16.Flags.SpliceFit

@[expose] public section

/-! # Pairing two arithmetic descriptions beneath an outer transfer -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
variable {r i : Fin (n+1)} (P : L.Canvas bg J)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Moving
variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {q : ℕ} {hq : q ≤ n+1}
  {W Z : Point n Y → ℂ} {D E : Tree n Y q} {g : Y → ℂ}
  {o : Prop} {s : ℝ}


variable {P}
omit [IsScalarTower ℝ ℂ Y] in
theorem Works.splice (h : P.Works W D hq) (k : P.Works Z E hq) (hle : q ≤ n) :
    P.Works (Tree.switchRow W Z) (D.splice E) hq := by
  refine ⟨?_,h.legal.splice k.legal,h.side.splice k.side h.legal k.legal,?_,?_,?_,
    fun M hs => (h.freezing M hs).splice (k.freezing M hs) hle⟩
  · intro x hx
    simp only [Tree.splice_root,Tree.switchRow,h.value hx,k.value hx]
  · intro a K hk hc d hd
    rw [Tree.splice_root]
    exact (h.parent a K hk hc d hd).choose_side (k.parent a K hk hc d hd) Tree.sign
  · intro A hs β m _ B U p T ord K hi
    exact (h.fits A hs T hi).splice (k.fits A hs T hi) h.legal k.legal hle
  exact fun A hs => JointAll.splice (h.joint A hs) (k.joint A hs) hle

omit [IsScalarTower ℝ ℂ Y] in
theorem Supports.splice (h : P.Supports W hq o g) (k : P.Supports Z hq o g) (hle : q ≤ n) :
    P.Supports (Tree.switchRow W Z) hq o g := by
  obtain ⟨D,hd,hc⟩ := h
  obtain ⟨E,he,hf⟩ := k
  refine ⟨D.splice E,hd.splice he hle,fun ho => ?_⟩
  have hh := hc ho
  have hk := hf ho
  have hv := hh.eq.trans hk.eq.symm
  exact ⟨hh.clean.splice hk.clean hv,(Tree.splice_center D E).trans hh.eq,
    fun A h => ConcentratesAll.splice (hh.limit A h) (hk.limit A h) (fun x _ => congrFun hv x)⟩

variable {u : Y → ℂ}
omit [IsScalarTower ℝ ℂ Y] in
lemma Normal.combine (h : P.Normal W hq g) (k : P.Normal Z hq u) {F : ℂ × ℂ → ℂ}
    (ha : ∀ y ∈ J, AnalyticAt ℂ F (g y,u y)) :
    P.Normal (fun x => F (W x,Z x)) hq (fun y => F (g y,u y)) := by
  let v x (j:Bool) := if j then W x else Z x
  let b y (j:Bool) := if j then g y else u y
  let p := fun x : Bool → ℂ => (x true,x false)
  have hp x : AnalyticAt ℂ p x := ((ContinuousLinearMap.proj true : (Bool → ℂ) →L[ℂ] ℂ).analyticAt x).prod
    ((ContinuousLinearMap.proj false : (Bool → ℂ) →L[ℂ] ℂ).analyticAt x)
  exact Normal.operation (W':=v) (G:=b) (F:=F ∘ p) (by rintro (_|_); exact k; exact h)
    (fun _ hy => (ha _ hy).comp_of_eq (hp _) rfl)

omit [IsScalarTower ℝ ℂ Y] in
lemma Normal.analytic (h : P.Normal W hq g) : AnalyticOnNhd ℂ g J := by
  obtain ⟨_,hd,hc⟩ := h
  rw [← (hc trivial).eq,Tree.center_array]
  exact hd.legal.analytic_array _

theorem Normal.adjust (h : P.Normal W hq g) (hk : AnalyticOnNhd ℂ u J) :
    P.Normal (fun x => W x+(u x.2 - g x.2)) hq u := by
  have hu := h.combine (P.ordinary (hk.sub h.analytic) hq)
    (F:=fun x => x.1+x.2) (fun _ _ => analyticAt_fst.add analyticAt_snd)
  exact hu.change id fun _ => funext fun y => by change g y+(u y-g y) = u y; ring

end Canvas
end Hilbert16.Flags.Layout

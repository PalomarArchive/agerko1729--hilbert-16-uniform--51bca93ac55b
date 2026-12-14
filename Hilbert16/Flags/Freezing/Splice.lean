module

public import Hilbert16.Flags.Freezing.SinceTree
public import Hilbert16.Flags.Splice

@[expose] public section

/-! At nonterminal active scales the sign selecting the lateral
formula is locally constant, even in ambient coordinates. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N q : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K M A B U p e : ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}

variable {k : ℕ}

omit [NormedSpace ℂ Y] in
lemma jetSize.congr {G : Point n Y → ℂ} (h : F =ᶠ[𝓝 z] G) (N) : jetSize N F z = jetSize N G z := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(h.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]

omit [NormedSpace ℝ Y] [NormedSpace ℂ Y] [NormedAddCommGroup Y] in
lemma lower_sign (i : Fin (n+1)) (z : Point n Y) : Tree.sign (lowerPoint i z) = Tree.sign z := by
  simp [Tree.sign,lowerPoint]

def RowFormula.choose (S : Bool → RowFormula n Y) : RowFormula n Y where
  live z := (S (Tree.sign z)).live z
  frozen z := (S (Tree.sign z)).frozen z

theorem FrozenAt.choose {G : Bool → Point n Y → ℂ} {P : Bool → RowFormula n Y}
    (h : ∀ j,L.FrozenAt bg i (G j) (P j) N r C z) (hz : (z.1 0).im ≠ 0) :
    L.FrozenAt bg i (fun w => G (Tree.sign w) w) (RowFormula.choose P) N r C z := by
  let a := lowerPoint i z
  let b := Tree.sign z
  have he : Tree.sign =ᶠ[𝓝 a] fun _ => b := by
    have hn : (a.1 0).im ≠ 0 := by simpa [a,lowerPoint] using hz
    simpa only [a,lower_sign] using Tree.sign_local hn
  let S := RowFormula.choose P
  have hl : S.live =ᶠ[𝓝 a] (P b).live := he.mono fun w hw => congrArg (fun j => (P j).live w) hw
  have hh := h b
  refine ⟨?_,hh.smooth.congr_of_eventuallyEq hl,hh.hol,hl.eq_of_nhds.trans hh.agrees,
    (jetSize.congr hl N).le.trans hh.growth,?_⟩
  · filter_upwards [he,hh.reads,hl] with w hw h' hh' v hv hq
    have ht : Tree.sign v = b := by rw [← lower_sign i v,hq]; exact hw
    exact (congrArg (fun j => G j v) ht).trans ((h' v hv hq).trans hh'.symm)
  have hq : S.live-S.frozen z =ᶠ[𝓝 a] (P b).live-(P b).frozen z := hl.sub .rfl
  exact (jetSize.congr hq N).symm ▸ hh.error

lemma Moving.active_sign [m.NeBot] (T : L.Moving m A B U p) (hi : i < Fin.last n)
    (he : e ∈ Ioc (0:ℝ) 1) (k : ℕ) : ∀ᶠ x in T.points k (T.active i e),(T.Z 0 x).im ≠ 0 := by
  have ht := ((T.active_zone i e k).trans (T.zone_le (Fin.zero_le i) k)).trans (T.sectors k 0)
  filter_upwards [(T.here k (T.annulus i)).filter_mono (T.active_annulus i k he),
    (T.Z_sign 0 k).filter_mono ht] with x hx hs hn
  have hh := hx.1.2 _ hi
  rw [TestPath.breadth,hs.2.mp hn,abs_zero,zero_mul] at hh
  norm_num at hh

theorem FreezingSince.choose {G : Bool → Point n Y → ℂ} (h : ∀ j,L.FreezingSince k M bg J i (G j))
    (hi : i < Fin.last n) : L.FreezingSince k M bg J i (fun w => G (Tree.sign w) w) := by
  choose S hs hh using h
  refine ⟨RowFormula.choose S,fun z y => hs (Tree.sign (z,y)) z y,?_⟩
  intro A hA β m _ B U p T ord K ho
  filter_upwards [eventually_all.mpr (fun j => hh j A hA T ho),TestPath.small_parameters one_pos] with e hh he N
  obtain ⟨r,hr,C,_,hC⟩ := T.freeze_simul_since (fun j => hh j N)
  exact ⟨r,hr,C,(hC.and (T.active_sign hi he k)).mono fun x hx => FrozenAt.choose hx.1 hx.2⟩

lemma FreezingSince.switch {G : Point n Y → ℂ} (hF : L.FreezingSince k M bg J i F)
    (hG : L.FreezingSince k M bg J i G) (hi : i < Fin.last n) :
    L.FreezingSince k M bg J i (Tree.switchRow F G) := by
  let H := fun (j : Bool) w => if j then F w else G w
  exact FreezingSince.choose (G := H) (fun j => by cases j <;> assumption) hi

theorem FreezingSinceTree.splice {D E : Tree n Y q} {h : q ≤ n+1} (hd : L.FreezingSinceTree k M bg J D h)
    (he : L.FreezingSinceTree k M bg J E h) (hq : q ≤ n) : L.FreezingSinceTree k M bg J (D.splice E) h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hd.1.switch he.1 hq,fun t => ih (hd.2 t) (he.2 t) (by omega)⟩

theorem FreezingOnTree.splice {D E : Tree n Y q} {h : q ≤ n+1}
    (hd : L.FreezingOnTree M bg J D h) (he : L.FreezingOnTree M bg J E h) (hq : q ≤ n) :
    L.FreezingOnTree M bg J (D.splice E) h := ((hd.since 0).splice (he.since 0) hq).on

end Hilbert16.Flags.Layout

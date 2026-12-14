module

public import Hilbert16.Flags.Freezing.SinceTree
public import Hilbert16.Flags.Freezing.Atom

@[expose] public section

/-! Negative-branch deletion changes no surviving row. Equality
of backgrounds as germs suffices to transport their frozen formulas. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N q : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K M A B U p e : ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}

open Generated
variable {k : ℕ} {D : Tree n Y q} {h : q ≤ n+1} {bh : Fin (n+1) → Y → ℂ}

lemma FreezingSinceTree.trim (hf : L.FreezingSinceTree k M bg J D h) : L.FreezingSinceTree k M bg J D.trim h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨hf.1,fun t => ?_⟩
    rcases lt_trichotomy t 0 with ht|rfl|ht
    · rw [Tree.trim_next_neg _ ht];exact zero _
    · rw [Tree.trim_center];exact ih (hf.2 0)
    rw [Tree.trim_next_pos _ ht];exact hf.2 _

lemma FreezingSinceTree.eraseAt [IsScalarTower ℝ ℂ Y] (hf : L.FreezingSinceTree k M bg J D h)
    (hM : 0 < M) (hd : D.Legal J) (v : Exponent q) : L.FreezingSinceTree k M bg J (D.eraseAt h v) h :=
  hf.plus ((FreezingOnTree.atom hM h v (fun _ hy => (hd.analytic_array _ _ hy).neg)).since k)

lemma FrozenAt.change (hf : L.FrozenAt bg i F S N r C z)
    (he : ∀ᶠ y in 𝓝 z.2,∀ j,L.dep j → bg j y = bh j y) : L.FrozenAt bh i F S N r C z := by
  refine ⟨?_,hf.smooth,hf.hol,hf.agrees,hf.growth,hf.error⟩
  filter_upwards [hf.reads,(continuous_snd.tendsto (lowerPoint i z)).eventually he] with w hw he v hv hu
  refine hw v (fun j hj => ?_) hu
  have ht := congrArg Prod.snd hu
  change v.2 = w.2 at ht
  have hp := hv j hj
  rw [← ht] at he
  rw [he j hj]
  exact hp

lemma FreezingSince.change (hf : L.FreezingSince k M bg J i F)
    (he : ∀ y ∈ J,∀ᶠ u in 𝓝 y,∀ j,L.dep j → bg j u = bh j u) : L.FreezingSince k M bh J i F := by
  obtain ⟨S,hs,hS⟩ := hf
  refine ⟨S,hs,?_⟩
  intro A hA β m _ B U p T ord K ho
  filter_upwards [hS A hA T (ho.change (fun y hy => (he y hy).self_of_nhds))] with e ht N
  obtain ⟨r,hr,C,hC⟩ := ht N
  refine ⟨r,hr,C,?_⟩
  have hu := ((ho.band.higher (Fin.zero_le i)).mem.filter_mono (T.active_zone i e 0)).filter_mono (T.later (Nat.zero_le k))
  filter_upwards [hC,hu] with x hx hu
  exact hx.change (he _ (ho.subset hu))

theorem FreezingSinceTree.change (hf : L.FreezingSinceTree k M bg J D h)
    (he : ∀ y ∈ J,∀ᶠ u in 𝓝 y,∀ j,L.dep j → bg j u = bh j u) : L.FreezingSinceTree k M bh J D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hf.1.change he,fun t => ih (hf.2 t)⟩

end Hilbert16.Flags.Layout

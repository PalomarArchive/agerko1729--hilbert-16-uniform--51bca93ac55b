module

public import Hilbert16.Flags.Variations.SingleBorder
public import Hilbert16.Flags.Variations.RecoveredPlace
public import Hilbert16.Flags.Variations.BorderMoves

@[expose] public section

/-! The original row-freezing tests suffice on either side
of each registered transition, including universal scenes. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B («Y»:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)


variable {j : Fin (n+1)} (hj : j=i ∨ j=prev i)
  {z : β → Point n (ι→ℂ)} {F : Point n (ι→ℂ) → ℂ} {S : RowFormula n (ι→ℂ)}
local notation "t" => (recoveredPlace ∘ z)
include hc hj

lemma border_priced (a : ℝ) : ∀ᶠ w in ℬ,L.Compensation j w 1 (jetPrice j w (recoveredPlace w) a) := by
  intro β m _ d B C p P Q h ht hp
  obtain ⟨_,T,_⟩ := h.fixedTest ht hc.analytic hc.symm hc.fixed le_rfl univ_mem 0 hp
  have he := T.border_part i side ⟨one_pos,le_rfl⟩ hj
  filter_upwards [h.border_place hc ht hp i side,
    (h.priced_cost ht hc.analytic hc.symm hc.fixed le_rfl hp ⟨one_pos,le_rfl⟩ one_pos j a).filter_mono he] with x hv hx
  simpa only [jetPrice,costHeight,hv] using hx

lemma border_size (k : Fin (n+1)) (hk : k ≤ j) :
    ∀ᶠ w in ℬ,‖w.1 k‖ ≤ Real.exp ((1+1/M)*(1+(w.1 j).re)) := by
  intro β m _ d B C p P Q h ht hp
  obtain ⟨_,T,_⟩ := h.fixedTest ht hc.analytic hc.symm hc.fixed le_rfl univ_mem 0 hp
  exact ((h.part_sizes ht hc.analytic hc.symm hc.fixed le_rfl hp ⟨one_pos,le_rfl⟩ j).2 k hk).filter_mono
    (T.border_part i side ⟨one_pos,le_rfl⟩ hj)

attribute [local irreducible] sampleBorder
theorem FreezeContext.border_active (hz : Tendsto z m ℬ) :
    ∃ H : Site L j z t m,Active H bg (lift y) := by
  have hj' : j ≤ i := hj.elim le_of_eq fun h => by rw [h];change i.val-1 ≤ i.val;omega
  have hu := ((sample_overlap hc.analytic hc.symm).pull hz).large j hj'
  have H : Site L j z t m := ⟨tendsto_atTop_mono (fun x => le_trans (le_add_of_nonneg_left zero_le_one)
    (le_add_of_nonneg_right (costHeight_nonneg j _))) hu,fun C => hz.eventually (border_priced hc hj C)⟩
  refine ⟨H,hz.eventually sample_balanced,fun k hk => ⟨1+1/M,?_⟩,sample_center.comp hz,hc.analytic⟩
  have hM : 0 < M := by linarith [hc.fixed.large]
  filter_upwards [hz.eventually (border_size hc hj k hk)] with x hx
  exact hx.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (costHeight_nonneg _ _)) (by positivity)))

theorem SingleBorder.uses (hz : L.SingleBorder y bg i side (map z m)) (hA : M ≤ A)
    (hf : L.RowFreezes bg y A j F S) : samples L j z t bg F S m := by
  obtain ⟨γ,k,d,B,C,p,P,Q,h,ht,hp,hw⟩ := hz
  rcases k.eq_or_neBot with h₀|h₀
  · have he : P.border p i side = ⊥ := bot_unique ((P.border_le ..).trans_eq h₀)
    rw [he,map_bot,le_bot_iff,map_eq_bot_iff] at hw
    exact fun _ => ⟨1,one_pos,0,by simp [hw]⟩
  obtain ⟨_,T,_⟩ := h.fixedTest ht hc.analytic hc.symm hc.fixed hA univ_mem 0 hp
  obtain ⟨δ,hδ,hr⟩ := ((TestPath.small_parameters one_pos).and (hf P h ht hp)).exists
  intro N
  obtain ⟨r,hr,C,hC⟩ := hr N
  refine ⟨r,hr,C,?_⟩
  have hd : ∀ᶠ w in map P.point (P.border p i side),L.FrozenAt bg j F S N r (jetPrice j w (recoveredPlace w) C) w := by
    apply eventually_map.mpr
    filter_upwards [h.border_place hc ht hp i side,hC.filter_mono (T.border_part i side hδ hj)] with x he hx
    simpa only [jetPrice,costHeight,he] using hx
  exact eventually_map.mp (hd.filter_mono hw)

def borderSight (hz : Tendsto z m ℬ) : L.Sight bg y j :=
  ⟨β,z,t,fun _ => m,.of_forall fun _ => hc.border_active hj hz⟩

theorem SingleBorder.first (hz : L.SingleBorder y bg i side (map z m)) (a : ℝ) :
    borderSight hc hj hz.le ∈ (Register.first L a bg y).active j := by
  rintro F ⟨S,hF⟩
  exact .of_forall fun _ => ⟨S,hz.uses hc hj (le_max_left M a) (hF _ (le_max_right M a))⟩

theorem Register.samples_border (C : L.Register bg y) (hz : Tendsto z m ℬ)
    (hs : borderSight hc hj hz ∈ C.active j) (hF : F ∈ C.panel.fields (j.val+1)) :
    ∃ S,samples L j z t bg F S m := by
  obtain ⟨_,hv⟩ := (C.fields_at.mp hF _ hs).exists
  exact hv

end Hilbert16.Flags.Layout

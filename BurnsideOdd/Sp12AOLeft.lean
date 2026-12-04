import BurnsideOdd.Sp12AOData
import BurnsideOdd.Sp12AGData
import BurnsideOdd.Sp12EH
import BurnsideOdd.Sp12AOFinal
import BurnsideOdd.Sp12AZOne

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AO

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12U CanAlt

section Edit

variable {α : Type*} {C : RankCtx α}

def GuardEdit (C : RankCtx α) (X P u S : List α) (pp : ℕ) : Prop :=
  ∃ (j : ℕ) (x₀ a₀ vv L₀ L' D₁ D₂ D₃ v' E₁ E₂ E₃ : List α), a₀ ∈ C.Root ∧
    (C.τ + 1) * a₀.length ≤ (u.drop j).length ∧ C.IsCompl a₀ (x₀ ++ u.drop j) vv ∧
    x₀.length < j + (C.S * a₀.length + (C.τ + 1) * a₀.length) ∧
    u.length + (4 * C.S + 3 * C.τ + 3) * a₀.length ≤ C.n * a₀.length ∧
    C.Type2 L₀ S vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ (X.drop pp) ∧
    E₂ = seg X (P.length + u.length) pp

theorem spell_of_edit (hC : C.Axioms) (hS : C.S = C.τ) {X P u S : List α} {pp lim : ℕ}
    (h : GuardEdit C X P u S pp) (hpX : pp ≤ X.length)
    (hl : pp - (P.length + u.length) ≤ lim) : SpellRef C u S lim := by
  obtain ⟨j, x₀, a₀, vv, L₀, L', D₁, D₂, D₃, v', E₁, E₂, E₃, ha, hk, hv, hx, hbd, T2, hE⟩ := h
  have hp := (hC.root_primitive a₀ ha).length_pos
  refine ⟨j, x₀, a₀, vv, L₀, L', D₁, D₂, D₃, v', E₁, E₂, E₃, X.drop pp, ha, hk, hv, ?_, T2, ?_⟩
  · have e1 : (2 * C.S + C.τ + 1) * a₀.length = 2 * (C.S * a₀.length) + C.τ * a₀.length + a₀.length := by ring
    have e2 : (4 * C.S + 3 * C.τ + 3) * a₀.length =
        4 * (C.S * a₀.length) + 3 * (C.τ * a₀.length) + 3 * a₀.length := by ring
    have e4 : (C.τ + 1) * a₀.length = C.τ * a₀.length + a₀.length := by ring
    have hSa : C.S * a₀.length = C.τ * a₀.length := by rw [hS]
    simp only [List.length_append, List.length_drop] at hk ⊢
    omega
  · rw [hE, S71d.length_seg X hpX]; omega

end Edit

section Tower

variable {m n k : ℕ}

theorem leftSp_edit (T : TowerFull m n 12 0 (k : ℕ∞)) (hn : 449 ≤ n) {X : Wd m}
    (H : (ctxR T).WordHyp (5 * 12 + 3) X) {lbl : ℕ} {b : Blk (Fin m × Bool)}
    (hlab : lbl ∈ (ctxR T).canCfgW (5 * 12 + 3) (thr n 12) mSeq (tieCR T X) X)
    (hb : BlkOK (ctxR T) (5 * 12 + 3) X lbl b) {pp : ℕ} (hp : b.p = pp) :
    ∃ P u S, Turned T (tieCR T) X P u S ∧ P.length + u.length ≤ pp ∧ pp ≤ X.length ∧
      (ctxR T).Side (seg X (P.length + u.length) pp) ∧
      S = seg X (P.length + u.length) pp ++ X.drop pp ∧ GuardEdit (ctxR T) X P u S pp := by
  have hC := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨a, P0, x0, k, y, S, b0, P, x, vv, L', D₁, D₂, E₁, E₂, R', h0, ha, hab, hv, hτ, hlt, T2,
    n1, n2, hD, hE, hf, -, -, -, hpR, -, -⟩ := hb
  obtain ⟨tr, -⟩ := GapMid.turned_of_occ T (tieCR T) hC H hlab h0
  have hw := TState.occ_word h0
  rw [TState.ofWord_word] at hw
  have hSX : S <:+ X := ⟨P0 ++ (x0 ++ k ++ y), hw.symm⟩
  have hRd : X.drop pp = R' := by
    rw [← hp, ← hpR]; exact drop_of_suffix (List.IsSuffix.trans (⟨E₂, T2.hR.symm⟩ : R' <:+ S) hSX)
  have hppX : pp ≤ X.length := by rw [← hp, ← hpR]; omega
  have hS : S = E₂ ++ X.drop pp := by rw [hRd]; exact T2.hR
  have hX : X = (P0 ++ (x0 ++ k ++ y)) ++ E₂ ++ X.drop pp := by
    have hw' := hw
    rw [hS] at hw'
    simpa only [List.append_assoc] using hw'
  have hl := congrArg List.length hX
  simp only [List.length_append, List.length_drop] at hl
  have hseg : seg X (P0.length + (x0 ++ k ++ y).length) pp = E₂ := by
    have := GapMid.seg_eq hX
    simp only [List.length_append] at this ⊢
    rw [show P0.length + (x0.length + k.length + y.length) + E₂.length = pp by omega] at this
    exact this
  obtain ⟨-, hb0, hfb, hkc⟩ := occAux_data _ _ _ h0
  have hbd := TState.ofWord_bounded hC H lbl (occAux_mem _ _ _ h0) P0 x0 k y S b0 h0
  have hdrop : (x0 ++ k ++ y).drop x0.length = k ++ y := by
    rw [List.append_assoc, List.drop_left]
  refine ⟨P0, x0 ++ k ++ y, S, tr, by simp only [List.length_append]; omega, hppX,
    by rw [hseg]; exact ⟨E₁, E₂, b.E, T2.triE, Or.inr (Or.inl rfl)⟩, by rw [hseg]; exact hS,
    x0.length, x, a, vv, P, L', D₁, D₂, b.D, b.v, E₁, E₂, b.E, ha, ?_, ?_, ?_, ?_, ?_, hseg.symm⟩
  · rw [hdrop, hab]; simp only [List.length_append]; omega
  · rw [hdrop, ← List.append_assoc]; exact hv
  · exact n1
  · rw [hab]; exact hbd
  · rw [hRd]; exact T2

end Tower

namespace Window

open Sp12C Sp12D Sp12E Sp12P Sp12P.Window Sp12AZ

variable {m n r : ℕ} (d : Sp12P.Window m n r)

theorem left_zeroS (odd : n%2=1) (hn : 449≤n) (fl : d.q≤d.c) (hl : 0<d.nl) {P u S : Wd m}
    (tr : Turned d.T (tieCR d.T) d.X P u S) (bf : P.length+u.length ≤ d.pp)
    (sd : S47.Short (ctxR d.T) 12 (seg d.X (P.length+u.length) d.pp))
    (named : ∀ S' : Wd m, (ctxR d.T).LongOcc 63 d.A P u S' → GuardData (ctxR d.T) d.X d.A P.length) :
    False := by
  obtain ⟨g,hg,gl,gr⟩ := d.raw_four hn
  have pl := d.grid_place hn (j:=g) (K:=3) (by omega) gl gr
  have near : d.near=d.pp := by dsimp only [Sp12P.Window.near];rw [max_eq_right fl];omega
  have low := pl.near_le
  have high := pl.le_far
  have len := length_pat d.Y d.w 3
  have vp := (d.patData hn).ypos
  have sh := d.raw_short hn (by omega)
  rw [near] at sh low
  have anc := d.fw.2.2.2.2.2.1
  have inst := d.fw.1.1
  obtain ⟨R,hR⟩ : d.l₀ <+: d.X := ⟨_,by rw [anc.1,List.append_assoc]⟩
  obtain ⟨R',hR'⟩ : d.l₀ <+: d.A := anc.2.1.trans inst.2.2.1
  obtain ⟨p₀,lo₀,hi₀,_⟩ := d.left_span hn (K:=0) hl
  have len0 := length_pat d.Y d.w 0
  have wp := Sp12AZ.Window.w_pos d hn
  have hg' : (ctxR d.T).LongOcc 63 (d.l₀++R) P u S := by rw [hR]; exact tr.1
  obtain ⟨S',og⟩ := L519.longOcc_common_prefix (R':=R') hg' (by omega)
  rw [hR'] at og
  exact Sp12AZ.oriented_zero d.T d.stage.property.1 odd hn (d.patData hn) pl.spell low high
    (d.bounds.2.1.trans d.bounds.2.2) d.fw.2.2.2.2.1 inst.1 tr bf sd sh og (named S' og)

theorem left_dataS (odd : n%2=1) (hn : 449≤n) (hl : 0<d.nl) {P u S S' : Wd m}
    (og : (ctxR d.T).LongOcc 63 d.A P u S')
    (se : ∃ W U V', SharedEnd ((TState.ofWord (ctxR d.T) 63 d.X).sys (ctxR d.T))
        ((TState.ofWord (ctxR d.T) 63 d.A).sys (ctxR d.T)) W U V' P.length)
    (cross : ∀ p₀ : ℕ, d.pp ≤ p₀ → p₀+d.w.length ≤ min d.qq d.l₀.length →
        seg d.X p₀ (p₀+d.w.length) = d.w →
      ∀ q, succOf P.length (TState.ofWord (ctxR d.T) 63 d.A).labels = some q →
        q < p₀+d.w.length →
        Sp12AZ.Keep (ctxR d.T) d.A P.length q ∨
          Sp12AZ.Corners ((TState.ofWord (ctxR d.T) 63 d.A).sys (ctxR d.T)) P.length q 88 25)
    (bf : P.length+u.length ≤ d.pp) :
    GuardData (ctxR d.T) d.X d.A P.length := by
  obtain ⟨W,U,V',h⟩ := se
  refine ⟨W,U,V',h,fun q succ => ?_⟩
  obtain ⟨p₀,lo,hi,sp⟩ := d.left_span hn (K:=0) hl
  have e0 : Pat d.Y d.w 0 = d.w := by
    simp only [GapMid.Pat, GapMid.pw, List.replicate_zero, List.flatten_nil, List.nil_append]
  rw [e0] at hi sp
  by_cases after : p₀+d.w.length ≤ q
  · have anc := d.fw.2.2.2.2.2.1
    have inst := d.fw.1.1
    have lz : d.l₀ <+: d.X := ⟨_,by rw [anc.1,List.append_assoc]⟩
    have la : d.l₀ <+: d.A := anc.2.1.trans inst.2.2.1
    obtain ⟨-,frame⟩ := shared_span lz la (by omega) sp
    obtain ⟨HA,-⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn inst.1
    have ts : (d.X.take p₀).length = p₀ := by
      have := (show p₀+d.w.length ≤ d.l₀.length by omega).trans lz.length_le
      rw [List.length_take]; omega
    exact Or.inl (Sp12AZ.keep_after_core d.T hn (d.patData hn) HA frame og (by omega) succ (by omega))
  · exact cross p₀ lo hi sp q succ (by omega)

end Window

end BurnsideOdd.Sp12AO

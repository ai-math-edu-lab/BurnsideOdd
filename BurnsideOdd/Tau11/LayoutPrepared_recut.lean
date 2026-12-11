import BurnsideOdd.Tau11.LayoutPrepared_countdec

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPREP

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E S47h

theorem type2_strip_both' {α : Type*} [DecidableEq α] {C : RankCtx α}
    {a L R D₁ D₂ D₃ E₁ E₂ E₃ P : List α} {t : ℕ}
    (line : FracPower a (D₂ ++ P ++ E₁))
    (left : S47.Short C t D₁) (right : S47.Short C t E₂) :
    ∃ lostL lostR : List α,
      L ++ D₁ = (L ++ P719.lcp D₃ D₁) ++ lostL ∧
      E₂ ++ R = lostR ++ (P719.dQ E₃ E₁ E₂ ++ R) ∧
      S47.Short C t lostL ∧ S47.Short C t lostR ∧
      FracPower a (P719.dQ D₃ D₁ D₂ ++ P ++ P719.lcp E₃ E₁) ∧
      L ++ D₃ ++ P ++ E₃ ++ R =
        (L ++ P719.lcp D₃ D₁) ++ P719.dM D₃ D₁ D₂ ++
        (P719.dQ D₃ D₁ D₂ ++ P ++ P719.lcp E₃ E₁) ++
        P719.dM E₃ E₁ E₂ ++ (P719.dQ E₃ E₁ E₂ ++ R) := by
  obtain ⟨l,hl⟩ := P719.lcp_prefix_right D₃ D₁
  obtain ⟨r,hr⟩ := P719.dQ_suffix E₃ E₁ E₂
  have fl : l <:+ D₁ := ⟨_,hl⟩
  have fr : r <+: E₂ := ⟨_,hr⟩
  refine ⟨l,r,?_,?_,left.infix fl.isInfix,right.infix fr.isInfix,?_,?_⟩
  · rw [List.append_assoc,hl]
  · rw [← List.append_assoc,hr]
  · obtain ⟨u,hu⟩ := P719.dQ_suffix D₃ D₁ D₂
    obtain ⟨v,hv⟩ := P719.lcp_prefix_right E₃ E₁
    apply S47.frac_sub line
    refine ⟨u,v,?_⟩
    calc
      _ = (u ++ P719.dQ D₃ D₁ D₂) ++ P ++ (P719.lcp E₃ E₁ ++ v) := by simp only [List.append_assoc]
      _ = _ := congrArg₂ (fun x y => x ++ P ++ y) hu hv
  · conv_lhs =>
      rw [P719.decomp D₃ D₁ D₂, P719.decomp E₃ E₁ E₂]
    simp only [List.append_assoc]

theorem type2_recut {m n k : ℕ} {T : TowerFull m n 11 0 (k : ℕ∞)} (ax : (ctxR T).Axioms)
    {Y X P w S a v L₀ R₀ D₁ D₂ W₁ W₂ E₁ E₂ W₃ : Wd m}
    (t : TurnG (ctxR T) Y X P w S a v) (hX : X = L₀ ++ (W₁ ++ W₂ ++ W₃) ++ R₀)
    (ty : (ctxR T).Type2 P S v L₀ D₁ D₂ W₁ W₂ E₁ E₂ W₃ R₀) :
    X = (L₀ ++ P719.lcp W₁ D₁) ++ P719.dM W₁ D₁ D₂ ++ (P719.dQ W₁ D₁ D₂ ++ W₂ ++ P719.lcp W₃ E₁) ++
        P719.dM W₃ E₁ E₂ ++ [] ++ (P719.dQ W₃ E₁ E₂ ++ R₀) ∧
      P719a.SideBitC (ctxR T) (P719.dM W₁ D₁ D₂) ∧ P719a.SideBitC (ctxR T) (P719.dM W₃ E₁ E₂) ∧
      (∃ b ∈ (ctxR T).Root, FracPower b (P719.dQ W₁ D₁ D₂ ++ W₂ ++ P719.lcp W₃ E₁)) ∧
      (∃ b ∈ (ctxR T).Root, FracPower b ([] : Wd m)) := by
  have ha := t.root
  have hvf : ∃ b ∈ (ctxR T).Root, FracPower b v := by
    rcases t.compl with hv | hv
    · have hvb : v <+: (List.replicate (ctxR T).n (winv (ctxR T).inv a)).flatten := ⟨_, hv.append_winv⟩
      exact ⟨winv (ctxR T).inv a, ax.root_inv a ha, ⟨(ctxR T).n, hvb.isInfix⟩⟩
    · obtain ⟨-, N, hN⟩ := hv
      exact ⟨a, ha, ⟨N, hN.isInfix⟩⟩
  obtain ⟨b, hb, hfb⟩ := hvf
  have sD1 : (ctxR T).Side D₁ := ⟨D₁, D₂, W₁, ty.triD, Or.inl rfl⟩
  have sE2 : (ctxR T).Side E₂ := ⟨E₁, E₂, W₃, ty.triE, Or.inr (Or.inl rfl)⟩
  have sD3 : (ctxR T).Side W₁ := ⟨D₁, D₂, W₁, ty.triD, Or.inr (Or.inr rfl)⟩
  have sE3 : (ctxR T).Side W₃ := ⟨E₁, E₂, W₃, ty.triE, Or.inr (Or.inr rfl)⟩
  have line : FracPower b (D₂ ++ W₂ ++ E₁) := by rw [← ty.hv]; exact hfb
  obtain ⟨lostL, lostR, -, -, -, -, frac, spell⟩ := type2_strip_both' (C := ctxR T) (L := L₀)
    (R := R₀) (D₃ := W₁) (E₃ := W₃) line (S47.side_short ax sD1) (S47.side_short ax sE2)
  refine ⟨?_, Or.inr ⟨W₁, sD3, ?_⟩, Or.inr ⟨W₃, sE3, ?_⟩, ⟨b, hb, frac⟩, ⟨b, hb, ⟨0, List.nil_infix⟩⟩⟩
  · rw [hX]; simpa only [List.append_nil, List.append_assoc] using spell
  · have d := P719.decomp W₁ D₁ D₂
    exact ⟨P719.lcp W₁ D₁, P719.dQ W₁ D₁ D₂, d.symm⟩
  · have d := P719.decomp W₃ E₁ E₂
    exact ⟨P719.lcp W₃ E₁, P719.dQ W₃ E₁ E₂, d.symm⟩

end BurnsideOdd.CLPREP

import BurnsideOdd.Sp12XStream
import BurnsideOdd.Sp12XTerminal

namespace BurnsideOdd.Sp12Y

open RankCtx RankR Ind S71 S71c S71d GapMid Sp12C Sp12X

variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

theorem comparison_inputs (hn : 449≤n) {A' E B' X L M R : Wd m}
    (prod : ProdInst T (T.dec k) A' E B') (anchor : Anchor12 T A' E B' X L M R) :
    ∃ A B, A∈(rankData T (tieCR T) (T.dec k)).Can ∧ B∈(rankData T (tieCR T) (T.dec k)).Can ∧
      (T.dec k A B).A'=A' ∧ (T.dec k A B).D₃=E ∧ (T.dec k A B).B'=B' ∧ L <+: A ∧ R <:+ B := by
  obtain ⟨A,B,hA,hB,rfl,rfl,rfl⟩ := prod
  have comp := Final.comp_ih2 T (T.dec k) (by decide) (by omega)
  obtain ⟨_,ea,eb,_,_⟩ := T.ih10 k le_rfl A B (comp hA) (comp hB)
  have la : (T.dec k A B).A' <+: A := ⟨_,by conv_rhs => rw [ea];simp only [List.append_assoc]⟩
  have rb : (T.dec k A B).B' <:+ B := ⟨_,eb.symm⟩
  exact ⟨A,B,hA,hB,rfl,rfl,rfl,anchor.2.2.2.1.trans la,anchor.2.2.2.2.1.trans rb⟩

theorem left_guard_cut {X L M C D F : Wd m} {s e pp qq : ℕ}
    (stretch : Align.StretchE T (tieCR T) X L M C s e pp qq D F)
    (left : pp < L.length) (pos : pp < qq) :
    ∃ P u S I, Turned T (tieCR T) X P u S ∧ (ctxR T).Side I ∧
      P.length+u.length+I.length=pp ∧ S=I++X.drop pp := by
  obtain ⟨P,u,S,I,turn,side,spell⟩ := stretch.2 left pos
  have end_le : qq≤X.length := stretch.1.2.2.2.1
  have lengths := congrArg List.length turn.1.1
  rw [spell] at lengths
  simp only [List.length_append,List.length_drop] at lengths
  exact ⟨P,u,S,I,turn,side,by omega,spell⟩

theorem right_guard_cut {X L M Y : Wd m} {pp qq : ℕ}
    (guard : CoreWide.RightS T X L M pp qq) (right : L.length+M.length < qq) (pos : pp < qq)
    (pass : Passes (ctxR T) Y) (cell : Y <:+: seg X pp qq) :
    ∃ P u S, Turned T (tieCR T) X P u S ∧ qq≤P.length ∧ SideBit T (seg X qq P.length) := by
  rcases guard with ⟨P,u,S,turn,gap,cut⟩ | empty | before
  · by_cases starts : pp < P.length
    · exact ⟨P,u,S,turn,gap starts⟩
    · rcases cut with le | ⟨_,_,c,hc,fc⟩
      · omega
      · have sub : seg X pp qq <:+: seg X P.length qq := seg_sub X (by omega) le_rfl
        exact (pass.2 c hc (S47.frac_sub fc (cell.trans sub))).elim
  · omega
  · omega

end BurnsideOdd.Sp12Y

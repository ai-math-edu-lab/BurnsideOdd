import BurnsideOdd.Sp12ZTerminal
import BurnsideOdd.Sp12YShortGrid
import BurnsideOdd.Sp12UFinal

namespace BurnsideOdd.Sp12Z

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12X Sp12Y

def PrefixChain (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 12 1) {X A L P u S : Wd m},
    X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-137) → A ∈ (rankData s.val (tieCR s.val) (s.val.dec 1)).Can →
    L <+: X → L <+: A → Turned s.val (tieCR s.val) X P u S → P.length+u.length < L.length →
    LeftChain (ctxR s.val) X P u L.length

def SuffixChain (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 12 1) {X B R P u S : Wd m},
    X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-137) → B ∈ (rankData s.val (tieCR s.val) (s.val.dec 1)).Can →
    R <:+ X → R <:+ B → Turned s.val (tieCR s.val) X P u S → X.length-R.length < P.length →
    RightChain (ctxR s.val) X P u (X.length-R.length)

variable {m n : ℕ}

private theorem witnesses (s : Final5.Stage3 m n 12 1) (hn : 449≤n) {A' E B' : Wd m}
    (prod : ProdInst s.val (s.val.dec 1) A' E B') :
    ∃ A B, A∈(rankData s.val (tieCR s.val) (s.val.dec 1)).Can ∧
      B∈(rankData s.val (tieCR s.val) (s.val.dec 1)).Can ∧ A' <+: A ∧ B' <:+ B := by
  obtain ⟨A,B,hA,hB,rfl,rfl,rfl⟩ := prod
  have comp := Final.comp_ih2 s.val (s.val.dec 1) (by decide) (by omega)
  obtain ⟨_,ea,eb,_,_⟩ := s.val.ih10 1 le_rfl A B (comp hA) (comp hB)
  exact ⟨A,B,hA,hB,⟨_,by conv_rhs => rw [ea];simp only [List.append_assoc]⟩,⟨_,eb.symm⟩⟩

theorem leftGuardChain_of_prefix (hn : 449≤n) (pc : PrefixChain m n) : LeftGuardChain m n := by
  intro s A B A' E B' V a₀ a₁ G pre suf kr mm h prod mark g P u S I turn run cut raw lx
  obtain ⟨Aw,_,ca,_,pa,_⟩ := witnesses s hn prod
  have spell : g.X = P ++ u ++ (I ++ g.X.drop g.pp) := by rw [← cut]; exact turn.1.1
  have lp : g.pp ≤ g.X.length := by
    have := g.cut.2.2.2.2.2.1; have := g.cut.2.2.2.2.1; omega
  have len := congrArg List.length spell
  simp only [List.length_append, List.length_drop] at len
  exact pc s g.scan ca ⟨(g.d++g.f++g.e)++g.R,by rw [g.old];simp only [List.append_assoc]⟩
    (g.inLeft.trans pa) turn (by omega)

theorem rightGuardChain_of_suffix (hn : 449≤n) (sc : SuffixChain m n) : RightGuardChain m n := by
  intro s A B A' E B' V a₀ a₁ G pre suf kr mm h prod mark g P u S turn pP qP run pq hq
  obtain ⟨_,Bw,_,cb,_,pb⟩ := witnesses s hn prod
  have ex : g.X.length-g.R.length = g.L.length+(g.d++g.f++g.e).length := by
    rw [g.old];simp only [List.length_append];omega
  have r := sc s g.scan cb ⟨g.L++(g.d++g.f++g.e),g.old.symm⟩ (g.inRight.trans pb) turn (by omega)
  rwa [ex] at r

theorem rankTwoProduct_of_lemma3 (odd : n%2=1) (hn : 449≤n) (pc : PrefixChain m n)
    (sc : SuffixChain m n) : RankTwoProduct m n 12 :=
  rankTwoProduct_of_chains odd hn (leftGuardChain_of_prefix hn pc) (rightGuardChain_of_suffix hn sc)

end BurnsideOdd.Sp12Z

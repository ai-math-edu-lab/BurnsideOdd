import BurnsideOdd.Sp12ZSites

namespace BurnsideOdd.Sp12Z

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12X Sp12Y

variable {m n : ℕ}

theorem clip_left_shape {A0 B0 L X : Wd m} {pp qq i j : ℕ} (lx : L <+: X) :
    ∃ α β, pp ≤ α ∧ β ≤ min qq L.length ∧
      (clipThree A0 B0 (seg L pp qq) i j).c = seg X α β ∧
      (pp < α → (clipThree A0 B0 (seg L pp qq) i j).a = [] ∧
        (clipThree A0 B0 (seg L pp qq) i j).b = []) := by
  obtain ⟨t,rfl⟩ := lx
  let k := A0.length+B0.length
  refine ⟨pp+(i-k),min (min qq L.length) (pp+(j-k)),by omega,min_le_left _ _,?_,?_⟩
  · simp only [clipThree]
    rw [seg_prefix (t:=t) pp qq,seg_seg']
  · intro lt
    simp only [clipThree]
    exact ⟨seg_nil_of_le (by omega),seg_nil_of_le (by omega)⟩

theorem clip_right_shape {B1 C1 Q R X : Wd m} {H pp qq i j : ℕ} (hx : X = Q ++ R)
    (hQ : Q.length = H) (qx : qq ≤ X.length) (hq : H < qq) :
    ∃ α β, H ≤ α ∧ pp ≤ α ∧ β ≤ qq ∧
      (clipThree (seg R (pp-H) (qq-H)) B1 C1 i j).a = seg X α β ∧
      (β < qq → (clipThree (seg R (pp-H) (qq-H)) B1 C1 i j).c = [] ∧
        (clipThree (seg R (pp-H) (qq-H)) B1 C1 i j).b = []) := by
  have rl : R.length = X.length-H := by rw [hx,List.length_append,hQ]; omega
  have eR : seg R (pp-H) (qq-H) = seg X (H+(pp-H)) qq := by
    rw [seg_suffix (Q:=Q),← hx,hQ,show H+(qq-H)=qq by omega]
  have len : (seg R (pp-H) (qq-H)).length = qq-(H+(pp-H)) := by
    rw [S71d.length_seg _ (by omega)]; omega
  refine ⟨H+(pp-H)+i,min qq (H+(pp-H)+j),by omega,by omega,min_le_left _ _,?_,?_⟩
  · simp only [clipThree]
    rw [eR,seg_seg']
  · intro lt
    simp only [clipThree]
    rw [len]
    constructor
    · rw [show j-(qq-(H+(pp-H))+B1.length)=0 by omega]; exact seg_nil_of_zero _
    · rw [show j-(qq-(H+(pp-H)))=0 by omega]; exact seg_nil_of_zero _

def LeftGuardChain (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 12 1) {A B A' E B' V a₀ a₁ G pre suf : Wd m} {kr mm},
    Pre s.val (tieCR s.val) (s.val.dec 1) A B A' E B' V a₀ a₁ G kr mm 12 pre suf →
    ProdInst s.val (s.val.dec 1) A' E B' → (13 ≤ mm ∨ Tight s.val V) →
    ∀ (g : RankPlacement s.val A' E B' V (q0 s.val (s.val.dec 1) A' E B' pre)) (P u S I : Wd m),
      Turned s.val (tieCR s.val) g.X P u S → P719a.Lr I → S = I ++ g.X.drop g.pp →
      g.pp < g.qq → g.pp < g.L.length → LeftChain (ctxR s.val) g.X P u g.L.length

def RightGuardChain (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 12 1) {A B A' E B' V a₀ a₁ G pre suf : Wd m} {kr mm},
    Pre s.val (tieCR s.val) (s.val.dec 1) A B A' E B' V a₀ a₁ G kr mm 12 pre suf →
    ProdInst s.val (s.val.dec 1) A' E B' → (13 ≤ mm ∨ Tight s.val V) →
    ∀ (g : RankPlacement s.val A' E B' V (q0 s.val (s.val.dec 1) A' E B' pre)) (P u S : Wd m),
      Turned s.val (tieCR s.val) g.X P u S → g.pp < P.length → g.qq ≤ P.length →
      P719a.Lr (seg g.X g.qq P.length) → g.pp < g.qq →
      g.L.length+(g.d++g.f++g.e).length < g.qq →
      RightChain (ctxR s.val) g.X P u (g.L.length+(g.d++g.f++g.e).length)

theorem rawTerminalSites_of_chains (hn : 449≤n) (lc : LeftGuardChain m n)
    (rc : RightGuardChain m n) : RawTerminalSites m n := by
  intro s A B A' E B' V a₀ a₁ G pre suf kr mm h prod mark placements pl
  obtain ⟨g⟩ := pl
  refine ⟨g,?_,?_⟩ <;> (
    let q := q0 s.val (s.val.dec 1) A' E B' pre
    let l := leftPieces g
    let r := rightPieces g
    have ij : g.fromCut ≤ g.toCut := by unfold RankPlacement.fromCut RankPlacement.toCut;omega
    have leq : g.leftPart=l.a++l.b++l.c := clipThree_spell _ _ _ ij
    have req : g.rightPart=r.a++r.b++r.c := clipThree_spell _ _ _ (Nat.sub_le_sub_right ij _)
    obtain ⟨win,len⟩ := pre_window s.val h
    have spell := g.spell win len
    rw [leq,req] at spell
    have lsub : l.c <:+: GapMid.pw V 12 := by
      rw [spell]
      exact (List.suffix_append _ _).isInfix.trans ((List.prefix_append _ _).isInfix.trans (List.prefix_append _ _).isInfix)
    have rsub : r.a <:+: GapMid.pw V 12 := by
      rw [spell]
      exact ((List.prefix_append _ _).isInfix.trans (List.prefix_append _ _).isInfix).trans (List.suffix_append _ _).isInfix
    obtain ⟨_,_,_,_,pq,qx,_,_,_,_,_,lg,rg⟩ := g.cut
    have root : ∃ c, c∈(ctxR s.val).Root := ⟨_,h.2.2.1.1⟩
    have nil : PeriodSlot (ctxR s.val) [] := ⟨_,h.2.2.1.1,0,List.nil_infix⟩)
  ·
    have lx : g.L <+: g.X := ⟨(g.d++g.f++g.e)++g.R,by rw [g.old];simp only [List.append_assoc]⟩
    obtain ⟨α,β,hα,hβ,ec,clip⟩ := clip_left_shape (A0:=seg (Cw s.val (s.val.dec 1) A' E B') (min q g.s) g.s)
      (B0:=g.D₀) (pp:=g.pp) (qq:=g.qq) (i:=g.fromCut) (j:=g.toCut) lx
    change (leftPieces g).c=_ at ec
    change (∀ _ : g.pp < α, (leftPieces g).a=[] ∧ (leftPieces g).b=[]) at clip
    rw [ec]
    by_cases ab : α < β
    swap
    · rw [seg_empty _ (by omega)];exact terminalSites_nil _ _ _
    have raw₁ : g.pp < g.qq := by omega
    have raw₂ : g.pp < g.L.length := by omega
    rcases lg with ⟨P,u,S,I,turn,run,cut⟩ | e | e
    · have stream : FracPower V (seg g.X α β) := ⟨12,by rw [← ec];exact lsub⟩
      have ts := left_terminal s.val hn h turn run cut (lc s h prod mark g P u S I turn run cut raw₁ raw₂)
        hα ab.le (by omega) lx.length_le stream
      exact TerminalSites.mono ts clip id
    · omega
    · omega
  ·
    let H := g.L.length+(g.d++g.f++g.e).length
    by_cases hq : H < g.qq
    swap
    · change TerminalSites _ (clipThree (seg g.R (g.pp-H) (g.qq-H)) _ _ _ _).a _ _
      simp only [clipThree]
      rw [show g.qq-H=0 by omega,seg_nil_of_zero,show seg ([] : Wd m) _ _ = [] by simp [seg]]
      exact terminalSites_nil _ _ _
    have hx : g.X = (g.L++(g.d++g.f++g.e)) ++ g.R := g.old
    obtain ⟨α,β,hH,hα,hβ,ec,clip⟩ := clip_right_shape (B1:=g.D₁)
      (C1:=seg (Cw s.val (s.val.dec 1) A' E B') g.t (max (q+12*V.length) g.t))
      (pp:=g.pp) (i:=g.fromCut-(g.leftText.length+g.midText.length))
      (j:=g.toCut-(g.leftText.length+g.midText.length)) hx (by simp only [H,List.length_append]) qx hq
    change (rightPieces g).a=_ at ec
    change (∀ _ : β < g.qq, (rightPieces g).c=[] ∧ (rightPieces g).b=[]) at clip
    rw [ec]
    by_cases ab : α < β
    swap
    · rw [seg_empty _ (by omega)];exact terminalSites_nil _ _ _
    have stream : FracPower V (seg g.X α β) := ⟨12,by rw [← ec];exact rsub⟩
    rcases rg with ⟨P,u,S,turn,c1,c2⟩ | e | e
    · by_cases pP : g.pp < P.length
      · obtain ⟨hqP,run⟩ := c1 pP
        have ts := right_terminal s.val hn h turn hqP run
          (rc s h prod mark g P u S turn pP hqP run (by omega) hq) hH ab.le hβ stream
        exact TerminalSites.mono ts id clip
      · rcases c2 with lt | ⟨le1,le2,c,hc,fc⟩
        · omega
        apply sites_restrict [(P.length,g.qq)] (g0:=α) (h:=β) le_rfl ab.le le_rfl (by omega)
        · intro s' mem; rw [List.mem_singleton.mp mem]; exact le1
        · intro s' mem; rw [List.mem_singleton.mp mem]; exact ⟨c,hc,fc⟩
        · intro s' mem _ _
          rw [List.mem_singleton.mp mem]
          exact Or.inl ⟨trivial,by simp only;omega⟩
        · intro i j ai ij jb miss
          rcases Nat.eq_or_lt_of_le ij with e | lt
          · rw [e,seg_empty _ le_rfl]; exact P719a.lr_nil
          · exact absurd ⟨by simp only;omega,by simp only;omega⟩
              (miss i le_rfl lt _ (List.mem_singleton_self _))
    · omega
    · omega

theorem terminalArmCovers_of_chains (hn : 449≤n) (lc : LeftGuardChain m n)
    (rc : RightGuardChain m n) : TerminalArmCovers m n :=
  terminalArmCovers_of_sites hn (rawTerminalSites_of_chains hn lc rc)

theorem rankTwoProduct_of_chains (odd : n%2=1) (hn : 449≤n) (lc : LeftGuardChain m n)
    (rc : RightGuardChain m n) : RankTwoProduct m n 12 :=
  rankTwoProduct_of_terminalArms odd hn (terminalArmCovers_of_chains hn lc rc)

end BurnsideOdd.Sp12Z

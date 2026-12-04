import BurnsideOdd.Sp12YTerminal

namespace BurnsideOdd.Sp12Z

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12X Sp12Y

variable {m : ℕ}

section Words

variable {α : Type*}

theorem seg_seg' (W : List α) (a b i j : ℕ) :
    seg (seg W a b) i j = seg W (a+i) (min b (a+j)) := by
  apply List.ext_getElem
  · simp only [seg, List.length_drop, List.length_take]; omega
  · intro k h1 h2
    simp only [seg, List.getElem_drop, List.getElem_take]
    congr 1
    omega

theorem seg_prefix {L t : List α} (i j : ℕ) : seg L i j = seg (L++t) i (min j L.length) := by
  apply List.ext_getElem
  · simp only [seg, List.length_drop, List.length_take, List.length_append]; omega
  · intro k h1 h2
    simp only [seg, List.length_drop, List.length_take] at h1
    simp only [seg, List.getElem_drop, List.getElem_take]
    rw [List.getElem_append_left (by omega)]

theorem seg_suffix {Q R : List α} (a b : ℕ) : seg R a b = seg (Q++R) (Q.length+a) (Q.length+b) := by
  apply List.ext_getElem
  · simp only [seg, List.length_drop, List.length_take, List.length_append]; omega
  · intro k h1 h2
    simp only [seg, List.length_drop, List.length_take] at h1
    simp only [seg, List.getElem_drop, List.getElem_take]
    rw [List.getElem_append_right (by omega)]
    congr 1
    omega

theorem seg_nil_of_le {W : List α} {i j : ℕ} (h : W.length ≤ i) : seg W i j = [] := by
  apply List.eq_nil_of_length_eq_zero
  simp only [seg, List.length_drop, List.length_take]
  omega

theorem seg_nil_of_zero {W : List α} (i : ℕ) : seg W i 0 = [] := by
  simp [seg]

end Words

theorem TerminalSites.mono {C : RankCtx (Fin m × Bool)} {W : Wd m} {l l' r r' : Prop}
    (h : TerminalSites C W l r) (hl : l → l') (hr : r → r') : TerminalSites C W l' r' := by
  obtain ⟨S,e,g⟩ := h
  exact ⟨S,fun p hp => (e p hp).imp (And.imp_left hl) (Or.imp (And.imp_left hr) id),g⟩

theorem terminalSites_nil (C : RankCtx (Fin m × Bool)) (l r : Prop) :
    TerminalSites C ([] : Wd m) l r := by
  refine ⟨∅,by simp,fun i j _ _ _ => ?_⟩
  rw [show seg ([] : Wd m) i j = [] by simp [seg]]
  exact P719a.lr_nil

def cutSlot {C : RankCtx (Fin m × Bool)} {X : Wd m} {α β : ℕ} (s : ℕ × ℕ)
    (h1 : s.1 < β) (h2 : α < s.2) (ord : s.1 ≤ s.2) (ab : α ≤ β) (hb : β ≤ X.length)
    (piece : PeriodSlot C (seg X s.1 s.2)) : Slot (PeriodSlot C) (seg X α β) where
  start := max s.1 α - α
  stop := min s.2 β - α
  ordered := by omega
  bound := by rw [S71d.length_seg _ hb]; omega
  text := by
    rw [seg_seg', show α+(max s.1 α-α)=max s.1 α by omega,
      show min β (α+(min s.2 β-α))=min s.2 β by omega]
    obtain ⟨c,hc,f⟩ := piece
    exact ⟨c,hc,S47.frac_sub f (S71d.seg_sub _ (le_max_left _ _) (min_le_left _ _))⟩

theorem sites_restrict {C : RankCtx (Fin m × Bool)} {X : Wd m} {g0 h α β : ℕ}
    {left right : Prop} (sites : List (ℕ × ℕ))
    (hg : g0 ≤ α) (ab : α ≤ β) (bh : β ≤ h) (hx : h ≤ X.length)
    (ord : ∀ s ∈ sites, s.1 ≤ s.2)
    (piece : ∀ s ∈ sites, PeriodSlot C (seg X s.1 s.2))
    (cls : ∀ s ∈ sites, s.1 < β → α < s.2 →
      (left ∧ s.1 ≤ α) ∨ (right ∧ β ≤ s.2) ∨
        (α ≤ s.1 ∧ s.2 ≤ β ∧ ∃ c ∈ C.Root, FracPower c (seg X s.1 s.2) ∧ 63*c.length ≤ s.2-s.1))
    (gap : ∀ i j, g0 ≤ i → i ≤ j → j ≤ h →
      (∀ x, i ≤ x → x < j → ∀ s ∈ sites, ¬(s.1 ≤ x ∧ x < s.2)) → P719a.Lr (seg X i j)) :
    TerminalSites C (seg X α β) left right := by
  have hb : β ≤ X.length := bh.trans hx
  have wl : (seg X α β).length = β-α := S71d.length_seg _ hb
  refine ⟨{p | ∃ s ∈ sites, s.1 < β ∧ α < s.2 ∧ p.start = max s.1 α - α ∧ p.stop = min s.2 β - α},
    ?_,?_⟩
  · rintro p ⟨s,mem,h1,h2,ps,pt⟩
    rcases cls s mem h1 h2 with ⟨l,le⟩ | ⟨r,le⟩ | ⟨le1,le2,c,hc,f,big⟩
    · exact Or.inl ⟨l,by omega⟩
    · exact Or.inr (Or.inl ⟨r,by rw [wl];omega⟩)
    · refine Or.inr (Or.inr ⟨c,hc,?_,?_⟩)
      · rw [ps,pt,seg_seg',show α+(max s.1 α-α)=s.1 by omega,
          show min β (α+(min s.2 β-α))=s.2 by omega]
        exact f
      · rw [ps,pt];omega
  · intro i j ij jl miss
    rw [wl] at jl
    rw [seg_seg',show min β (α+j)=α+j by omega]
    apply gap (α+i) (α+j) (by omega) (by omega) (by omega)
    intro x lx xj s mem ⟨sx,xs⟩
    have h1 : s.1 < β := by omega
    have h2 : α < s.2 := by omega
    exact miss (x-α) (by omega) (by omega) (cutSlot s h1 h2 (ord s mem) ab hb (piece s mem))
      ⟨s,mem,h1,h2,rfl,rfl⟩ ⟨by simp only [cutSlot];omega,by simp only [cutSlot];omega⟩

def LeftChain (C : RankCtx (Fin m × Bool)) (X P u : Wd m) (h : ℕ) : Prop :=
  ∃ (sites : List (ℕ × ℕ)) (r : ℕ), r ≤ h ∧ PeriodSlot C (seg X r h) ∧
    (∀ s ∈ sites, OccAt C 63 X s.1 (seg X s.1 s.2) ∧ P.length < s.1 ∧ s.2 < h ∧
      ∃ c ∈ C.Root, FracPower c (seg X s.1 s.2) ∧ 77*c.length ≤ s.2-s.1) ∧
    ∀ i j, P.length+u.length ≤ i → i ≤ j → j ≤ h →
      (∀ x, i ≤ x → x < j → x < r ∧ ∀ s ∈ sites, ¬(s.1 ≤ x ∧ x < s.2)) → P719a.Lr (seg X i j)

def RightChain (C : RankCtx (Fin m × Bool)) (X P u : Wd m) (h : ℕ) : Prop :=
  ∃ (sites : List (ℕ × ℕ)) (r : ℕ), h ≤ r ∧ PeriodSlot C (seg X h r) ∧
    (∀ s ∈ sites, OccAt C 63 X s.1 (seg X s.1 s.2) ∧ h < s.1 ∧ s.2 < P.length+u.length ∧
      ∃ c ∈ C.Root, FracPower c (seg X s.1 s.2) ∧ 77*c.length ≤ s.2-s.1) ∧
    ∀ i j, h ≤ i → i ≤ j → j ≤ P.length →
      (∀ x, i ≤ x → x < j → r ≤ x ∧ ∀ s ∈ sites, ¬(s.1 ≤ x ∧ x < s.2)) → P719a.Lr (seg X i j)

variable {n : ℕ} (T : TowerFull m n 12 0 (1 : ℕ∞))

private theorem root_pos' (hn : 449 ≤ n) {c : Wd m} (hc : c ∈ (ctxR T).Root) : 0 < c.length :=
  ((hyps T (by omega) (by decide) (by omega)).1.root_primitive c hc).length_pos

theorem left_terminal (hn : 449 ≤ n)
    {A B A' E B' V a₀ a₁ G pre suf : Wd m} {kr mm}
    (h : Pre T (tieCR T) (T.dec 1) A B A' E B' V a₀ a₁ G kr mm 12 pre suf)
    {X P u S I : Wd m} {pp α β hL : ℕ}
    (turn : Turned T (tieCR T) X P u S) (run : P719a.Lr I) (cut : S = I ++ X.drop pp)
    (chain : LeftChain (ctxR T) X P u hL) (hα : pp ≤ α) (ab : α ≤ β) (bh : β ≤ hL)
    (hx : hL ≤ X.length) (stream : FracPower V (seg X α β)) :
    TerminalSites (ctxR T) (seg X α β) (pp < α) True := by
  obtain ⟨sites,r,rh,rp,strict,gaps⟩ := chain
  have spell : X = P ++ u ++ (I ++ X.drop pp) := by rw [← cut]; exact turn.1.1
  have lp : pp = P.length+u.length+I.length := by
    have e := congrArg List.length spell
    simp only [List.length_append, List.length_drop] at e
    omega
  have pos {s : ℕ × ℕ} (mem : s ∈ sites) : s.1 < s.2 := by
    obtain ⟨_,_,_,c,hc,_,big⟩ := strict s mem
    have := root_pos' T hn hc
    omega
  apply sites_restrict (sites ++ [(r,hL)]) (g0 := P.length+u.length) (h := hL) (by omega) ab bh hx
  · intro s mem
    rcases List.mem_append.mp mem with m1 | m2
    · exact (pos m1).le
    · rw [List.mem_singleton.mp m2]; exact rh
  · intro s mem
    rcases List.mem_append.mp mem with m1 | m2
    · obtain ⟨_,_,_,c,hc,f,_⟩ := strict s m1
      exact ⟨c,hc,f⟩
    · rw [List.mem_singleton.mp m2]; exact rp
  · intro s mem h1 h2
    rcases List.mem_append.mp mem with m1 | m2
    · obtain ⟨occ,after,_,c,hc,f,big⟩ := strict s m1
      have lt := pos m1
      by_cases far : β ≤ s.2
      · exact Or.inr (Or.inl ⟨trivial,far⟩)
      by_cases near : α ≤ s.1
      · obtain ⟨a,ha,fa,la⟩ := occ.root
        rw [S71d.length_seg _ (by omega)] at la
        exact Or.inr (Or.inr ⟨near,by omega,a,ha,fa,la⟩)
      by_cases clip : pp < α
      · exact Or.inl ⟨clip,by omega⟩
      exfalso
      have eq : α = pp := by omega
      rw [eq] at stream
      have w : X = P ++ u ++ I ++ seg X pp β ++ X.drop β := by
        conv_lhs => rw [spell, ← S71d.seg_drop X (show pp ≤ β by omega)]
        simp only [List.append_assoc]
      have small := rankTwo_small_entrant T hn h w ⟨P,S,turn.1,rfl⟩ occ run stream after
        (by
          rw [S71d.length_seg _ (by omega)]
          simp only [List.length_append]
          rw [S71d.length_seg _ (by omega)]
          omega) hc f
      rw [S71d.length_seg _ (by omega)] at small
      omega
    · rw [List.mem_singleton.mp m2] at h1 h2 ⊢
      exact Or.inr (Or.inl ⟨trivial,bh⟩)
  · intro i j gi ij jh miss
    apply gaps i j gi ij jh
    intro x ix xj
    have no := fun s mem => miss x ix xj s (List.mem_append_left _ mem)
    have nr := miss x ix xj (r,hL) (List.mem_append_right _ (List.mem_singleton_self _))
    exact ⟨by simp only at nr; omega,no⟩

theorem right_terminal (hn : 449 ≤ n)
    {A B A' E B' V a₀ a₁ G pre suf : Wd m} {kr mm}
    (h : Pre T (tieCR T) (T.dec 1) A B A' E B' V a₀ a₁ G kr mm 12 pre suf)
    {X P u S : Wd m} {qq α β H : ℕ}
    (turn : Turned T (tieCR T) X P u S) (hq : qq ≤ P.length)
    (run : P719a.Lr (seg X qq P.length))
    (chain : RightChain (ctxR T) X P u H) (hα : H ≤ α) (ab : α ≤ β) (bq : β ≤ qq)
    (stream : FracPower V (seg X α β)) :
    TerminalSites (ctxR T) (seg X α β) True (β < qq) := by
  obtain ⟨sites,r,hr,rp,strict,gaps⟩ := chain
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have px : P.length+u.length ≤ X.length := by
    have e := congrArg List.length turn.1.1
    simp only [List.length_append] at e
    omega
  have guard : OccAt (ctxR T) 63 X P.length u := ⟨P,S,turn.1,rfl⟩
  have pos {s : ℕ × ℕ} (mem : s ∈ sites) : s.1 < s.2 := by
    obtain ⟨_,_,_,c,hc,_,big⟩ := strict s mem
    have := root_pos' T hn hc
    omega
  apply sites_restrict ((H,r) :: sites) (g0 := H) (h := P.length) hα ab (by omega) (by omega)
  · intro s mem
    rcases List.mem_cons.mp mem with m1 | m2
    · rw [m1]; exact hr
    · exact (pos m2).le
  · intro s mem
    rcases List.mem_cons.mp mem with m1 | m2
    · rw [m1]; exact rp
    · obtain ⟨_,_,_,c,hc,f,_⟩ := strict s m2
      exact ⟨c,hc,f⟩
  · intro s mem h1 h2
    rcases List.mem_cons.mp mem with m1 | m2
    · rw [m1] at h1 h2 ⊢
      exact Or.inl ⟨trivial,hα⟩
    obtain ⟨occ,after,before,c,hc,f,big⟩ := strict s m2
    have lt := pos m2
    by_cases near : s.1 ≤ α
    · exact Or.inl ⟨trivial,near⟩
    by_cases inside : s.2 ≤ β
    · obtain ⟨a,ha,fa,la⟩ := occ.root
      rw [S71d.length_seg _ (by omega)] at la
      exact Or.inr (Or.inr ⟨by omega,inside,a,ha,fa,la⟩)
    by_cases clip : β < qq
    · exact Or.inr (Or.inl ⟨clip,by omega⟩)
    exfalso
    have eq : β = qq := by omega
    have vl : (seg X s.1 s.2).length = s.2-s.1 := S71d.length_seg _ (by omega)
    have sp : s.1 < P.length := by
      by_contra! ge
      rcases Nat.eq_or_lt_of_le ge with e | lt'
      · rw [← e] at occ
        have := congrArg List.length (guard.unique occ)
        omega
      · have := guard.lt_end ax (by change 13≤63;decide) occ lt'
        omega
    obtain ⟨g,hg,fg,_⟩ := guard.root
    have ov := occ.overlap ax guard sp hc f hg fg
    change s.1 + _ < P.length + (12+1) * min c.length g.length at ov
    have mn := Nat.min_le_left c.length g.length
    let e' := min s.2 P.length
    have sh : S47.Short (ctxR T) 64 (seg X α qq ++ seg X qq P.length) :=
      (stream_short T hn h _ (by rw [← eq]; exact stream)).append (run_one_short T hn run)
    rw [GapMid.seg_append X (by omega) hq (by omega)] at sh
    have part := sh c hc (seg X s.1 e') (S71d.seg_sub _ (by omega) (by omega))
      (S47.frac_sub f (S71d.seg_sub _ le_rfl (by omega)))
    rw [S71d.length_seg _ (by omega)] at part
    rw [vl] at ov
    have := Nat.mul_le_mul_left 13 mn
    omega
  · intro i j gi ij jh miss
    apply gaps i j gi ij jh
    intro x ix xj
    have no := fun s mem => miss x ix xj s (List.mem_cons_of_mem _ mem)
    have nr := miss x ix xj (H,r) (List.mem_cons_self ..)
    exact ⟨by simp only at nr; omega,no⟩

end BurnsideOdd.Sp12Z

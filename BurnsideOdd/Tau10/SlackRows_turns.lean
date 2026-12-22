import BurnsideOdd.Tau10.SlackRows_middle
import BurnsideOdd.Tau10.SlackRows_factor

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind Final S47h WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

variable (r : RealizedRow w true)
    (key : (r.kind, Budget.tuple r.b) ∈ ledger .p8Slack) (odd : n%2=1) (floor : 377 ≤ n)

private theorem seeds {g : ProductCuts w} {o : Operands w} (h : PrepInput g o)
    (floor : 377 ≤ n) (deficit : n*h.a.length < h.u.length+32*h.a.length) :
    53*h.a.length < h.x.length ∧ 53*h.a.length < h.y.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,root,fu,_,spell,short,_,lx,ly,_⟩ := h.seam
  have core := short _ root _ (List.infix_refl _) (S47.frac_sub fu ⟨h.x,h.y,spell.symm⟩)
  change h.core.length < 40*h.a.length at core
  change (h.x.length:ℚ) ≤ ((n:ℚ)/2+3*10+1)*h.a.length at lx
  change (h.y.length:ℚ) ≤ ((n:ℚ)/2+3*10+1)*h.a.length at ly
  have sum := congrArg List.length spell
  simp only [List.length_append] at sum
  have ends : n*h.a.length < h.x.length+h.y.length+72*h.a.length := by omega
  have ends' : (n:ℚ)*h.a.length < h.x.length+h.y.length+72*(h.a.length:ℚ) := by exact_mod_cast ends
  have fl : (377:ℚ)*h.a.length ≤ (n:ℚ)*h.a.length := by exact_mod_cast Nat.mul_le_mul_right h.a.length floor
  constructor
  · exact_mod_cast (by nlinarith : (53:ℚ)*h.a.length < h.x.length)
  · exact_mod_cast (by nlinarith : (53:ℚ)*h.a.length < h.y.length)

private theorem common_lcp {α : Type*} [DecidableEq α] (u x y : List α) :
    P719.lcp (u++x) (u++y) = u++P719.lcp x y := by
  induction u with
  | nil => simp
  | cons a t ih => simp [P719.lcp,ih]

theorem forward_backward_read {L d D e₁ K e₂ ρ S tail : Wd m}
    (left : D = d++e₁++K) (right : tail = FreeGroup.invRev K ++ e₂ ++ ρ)
    (reduced : FreeGroup.reduce (L++d++e₁++(e₂++(ρ++S))) = L++d++e₁++(e₂++(ρ++S))) :
    P719.lcp (FreeGroup.invRev (L++D)) tail = FreeGroup.invRev K := by
  let u := L++d++e₁
  have link : FreeGroup.reduce (u++((e₂++ρ)++S)) = u++((e₂++ρ)++S) := by
    simpa [u,List.append_assoc] using reduced
  have stop : P719.lcp (FreeGroup.invRev u) (e₂++ρ) = [] := by
    generalize ex : FreeGroup.invRev u = F
    generalize ey : e₂++ρ = G
    cases F with
    | nil => simp [P719.lcp]
    | cons a A =>
      cases G with
      | nil => simp [P719.lcp]
      | cons b B =>
        have ne : a ≠ b := by
          rintro rfl
          have inv := congrArg FreeGroup.invRev ex
          simp only [FreeGroup.invRev_invRev] at inv
          apply Sp12E.junction_of_reduce link (FreeGroup.invRev A) (B++S) (a.1,!a.2)
          · simpa [FreeGroup.invRev] using inv
          · simp [ey,TowerGlue.linv]
        simp [P719.lcp,ne]
  have word : L++D = u++K := by simp [u,left,List.append_assoc]
  rw [word,FreeGroup.invRev_append,right,List.append_assoc,common_lcp,stop,List.append_nil]

set_option maxHeartbeats 800000 in
include odd floor key in
theorem ordinary_factor (h : PrepInput r.a.cuts r.a.ops)
    {d₁ d₂ d₃ rem e₁ e₂ e₃ v₀ Y : Wd m}
    (p : s.val.TurnP1 (k+1) h.a h.P r.a.cuts.left d₁ d₂ d₃ v₀ Y)
    (two : (ctxR s.val).Type2 h.P h.S h.v r.a.cuts.left d₁ d₂ d₃ rem e₁ e₂ e₃ r.a.cuts.right)
    (middle : r.a.cuts.middle = d₃++rem++e₃)
    (below : h.u.length < n*h.a.length)
    (spell : r.a.p = ⟨r.a.cuts.left++P719.lcp d₃ d₁,P719.dM d₃ d₁ d₂,
      P719.dQ d₃ d₁ d₂ ++ rem ++ P719.lcp e₃ e₁,P719.dM e₃ e₁ e₂,[],
      P719.dQ e₃ e₁ e₂ ++ r.a.cuts.right⟩) :
    let Qend := r.a.cuts.left++d₃++rem++P719.lcp e₃ e₁
    ∃ t S' v W M E₁ E₂ E₃ R,
      TurnG (ctxR s.val) r.a.ops.A W h.P (h.x++t) S' h.a v ∧
      (ctxR s.val).Type2 h.P S' v r.a.cuts.left d₁ d₂ d₃ M E₁ E₂ E₃ R ∧
      rem++e₁ <+: M ∧ Qend <+: W ∧ Qend <+: r.a.cuts.X ∧ h.v.length < 32*h.a.length := by
  obtain ⟨_,_,_,_,_,_,_,X,tg,_,_,_,_,root,_⟩ := h.seam
  have neg : (ctxR s.val).IsCompl h.a h.u h.v := by
    rcases tg.compl with yes|ex
    · exact yes
    · have z := ex.length
      change h.u.length = n*h.a.length+h.v.length at z
      omega
  let inv := winv (ctxR s.val).inv
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have ir := ax.root_inv _ root
  have ray : h.v <+: (List.replicate n (inv h.a)).flatten := ⟨_,neg.append_winv⟩
  have fv : FracPower (inv h.a) h.v := ⟨n,ray.isInfix⟩
  have fM := S47.frac_sub fv (⟨d₂,e₁,two.hv.symm⟩ : rem <:+: h.v)
  have sh := interior_short r key floor
  rw [spell] at sh
  have mr : rem <:+: interior r.a.p := by
    rw [spell]
    exact ⟨P719.dM d₃ d₁ d₂ ++ P719.dQ d₃ d₁ d₂,P719.lcp e₃ e₁ ++ P719.dM e₃ e₁ e₂,by simp [interior,List.append_assoc]⟩
  rw [spell] at mr
  have lM := sh _ ir _ mr fM
  have near := p.hD₂
  have far := (S47.side_short ax two.side_E₁) _ ir _ (List.infix_refl _)
    (S47.frac_sub fv (two.hv ▸ (List.suffix_append _ e₁).isInfix))
  change e₁.length < 10*(inv h.a).length at far
  have invlen : (inv h.a).length = h.a.length := winv_length ..
  rw [invlen] at far
  change rem.length < 12*(inv h.a).length at lM
  rw [invlen] at lM
  have mass := neg.length
  change h.u.length + h.v.length = n*h.a.length at mass
  have lens := congrArg List.length two.hv
  simp only [List.length_append] at lens
  have vb : h.v.length < 32*h.a.length := by omega
  have seed := (seeds h floor (by omega)).1
  obtain ⟨t,S',v,W,rest,M,E₁,E₂,E₃,R,turn,tw,_,_,far',Z⟩ :=
    factor_on_first h odd floor p (by omega)
  have comp : (ctxR s.val).IsCompl h.a (h.x++t) v := by
    rcases turn.compl with yes|ex
    · exact yes
    · have exlen := ex.length
      change (h.x++t).length = n*h.a.length+v.length at exlen
      have pos := (ax.root_primitive _ root).length_pos
      have zq : ((n*h.a.length:ℕ):ℚ) ≤ (h.x++t).length := by exact_mod_cast (by omega : n*h.a.length ≤ (h.x++t).length)
      push_cast at zq
      have fn := Nat.mul_le_mul_right h.a.length floor
      have fq : (377:ℚ)*h.a.length ≤ (n:ℚ)*h.a.length := by exact_mod_cast fn
      nlinarith
  have ml := comp.length
  change (h.x++t).length+v.length = n*h.a.length at ml
  have len := congrArg List.length tw.hv
  simp only [List.length_append] at len
  have long : h.v.length ≤ d₂.length+M.length := by
    have fq : (377:ℚ)*h.a.length ≤ (n:ℚ)*h.a.length := by exact_mod_cast Nat.mul_le_mul_right h.a.length floor
    have zlen : (74:ℕ)*h.a.length+(h.x++t).length ≤ n*h.a.length := by
      exact_mod_cast (by nlinarith : (74:ℚ)*h.a.length+(h.x++t).length ≤ (n:ℚ)*h.a.length)
    omega
  have vray : v <+: (List.replicate n (inv h.a)).flatten := ⟨_,comp.append_winv⟩
  have pm : d₂++M <+: v := ⟨E₁,tw.hv.symm⟩
  obtain ⟨extra,he⟩ := List.prefix_of_prefix_length_le ray (pm.trans vray) (by simpa using long)
  rw [two.hv] at he
  have sub : rem++e₁ <+: M := ⟨extra,List.append_cancel_left (by simpa only [List.append_assoc] using he : d₂++((rem++e₁)++extra)=d₂++M)⟩
  have shortpre : rem++P719.lcp e₃ e₁ <+: M := by
    obtain ⟨F,hF⟩ := P719.lcp_prefix_right e₃ e₁
    exact (show rem++P719.lcp e₃ e₁ <+: rem++e₁ from ⟨F,by rw [List.append_assoc,hF]⟩).trans sub
  refine ⟨t,S',v,W,M,E₁,E₂,E₃,R,turn,tw,sub,?_,?_,vb⟩
  · rw [turn.hB,tw.hres]
    obtain ⟨F,hF⟩ := shortpre
    exact ⟨F++E₃++R,by simp only [List.append_assoc] at hF ⊢; rw [←hF]; simp [List.append_assoc]⟩
  · rw [X,middle]
    obtain ⟨F,hF⟩ := P719.lcp_prefix_left e₃ e₁
    exact ⟨F++r.a.cuts.right,by simpa only [List.append_assoc] using congrArg (fun z => r.a.cuts.left++d₃++rem++z++r.a.cuts.right) hF⟩

end BurnsideOdd.TenRows.SlackRows

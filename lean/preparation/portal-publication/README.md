# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Asymptotic count of labelled Latin squares

## Original statement

    Erdős asked for an asymptotic formula for the number of Latin squares. Let $L(n)$ count the labelled Latin squares of order $n$. Prove that the explicit answer given by Mineev and Devin has relative error tending to zero.
    
    $$\lim_{n\to\infty}\frac{L(n)}{e^{5/6-n/2}\,\dfrac{(n!)^{3n}}{(n^2)!}}=1.$$

## Source or original work

    Daniel Alex Mineev and Devin, Resolving Erdős Problem 725, Corollary 1.2. Paul Erdős recorded the enumeration problem on page 11 of his 1981 author-archive version.

## Definitions and assumptions

    Let $n$ range over the positive integers. A Latin square of order $n$ is an $n\times n$ array in which every row and column contains each of the symbols $1,\ldots,n$ exactly once. Row, column and symbol labels are fixed. Arrays that differ in any entry are counted separately.

## Source attribution

Authors: Daniel Alex Mineev, Devin (Cognition AI software agent)

Location: Resolving Erdős Problem 725, Corollary 1.2 on page 2 and Remark 1.3 on page 3.

Registration kind: `written-result`

Erdős posed the enumeration problem in his 1981 paper. Dilan Steven Mejia stated the leading-order formula in his 2026 preprint and proved its equivalence to central-cut decoupling. Daniel Alex Mineev and Devin, a Cognition AI software agent, gave the written proof in Corollary 1.2 of Resolving Erdős Problem 725 and the corresponding Lean proof. The paper credits the Devin agents with producing the proof, formalization and manuscript under Mineev’s direction and review. The count specializes the definitions of the Formal Conjectures authors.

Previous manuscript commit: `da3b8b9ec9c42aaa9332a4b1a057b5ab789b917a`

## 中文题名

有标号拉丁方的渐近计数公式

## 中文题面

Erdős 问拉丁方的数目有怎样的渐近公式。记 $L(n)$ 为 $n$ 阶有标号拉丁方的数目。证明 Mineev 与 Devin 给出的下列显式公式的相对误差趋于零。

$$\lim_{n\to\infty}\frac{L(n)}{e^{5/6-n/2}\,\dfrac{(n!)^{3n}}{(n^2)!}}=1.$$

## 中文假设

令 $n$ 取正整数。一个 $n$ 阶拉丁方是 $n\times n$ 的方阵，每行和每列均恰好包含符号 $1,\ldots,n$ 各一次。行、列及符号的标号均固定。任一位置的条目不同即计作不同的方阵。

## 中文来源说明

Daniel Alex Mineev 与 Devin，《Resolving Erdős Problem 725》，推论 1.2。保罗·埃尔德什在 1981 年作者存档第 11 页提出了计数问题。

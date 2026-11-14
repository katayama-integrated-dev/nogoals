import Site.Blocks
import Site.Config

namespace NoGoalsSite.Bodies

open NoGoals.DSL (L)

def about : List Block := [
  .section (some (NoGoals.Segment.lit "operator")) ⟨"運営者", "Operator"⟩ [
    .linked [[
      .text ⟨s!"nogoals.org は、{company.ja}（{company.en}）の片山数理事業本部（Katayama Mathematical Sciences）が運営しています。このサイト自体も {product} でビルドしており、ビルドで検査した内容は",
             s!"nogoals.org is run by Katayama Mathematical Sciences, a division of {company.en} ({company.ja}). The site is built with {product} itself; the "⟩,
      .report ⟨"検証レポート", "verification report"⟩,
      .text ⟨"で確認できます。", " shows what the build checked."⟩]]
  ],
  .section (some (NoGoals.Segment.lit "source")) ⟨"ソースコードとライセンス", "Source and licence"⟩ [
    .linked [[
      .text ⟨s!"{product} は、Apache License 2.0 のもとで公開しているオープンソースソフトウェアです。ソースコード、変更履歴、セキュリティポリシーは ",
             s!"{product} is open source under the Apache License 2.0. The code, the changelog and the security policy are at "⟩,
      .external (.https "github.com" ⟨repoPath⟩) (L.same s!"github.com{repoPath}"),
      .text ⟨s!" にあります。このライセンスは、{product} の名称に関する権利を付与するものではありません。",
             s!". The licence grants no rights to the {product} name."⟩]]
  ],
  .section (some (NoGoals.Segment.lit "privacy")) ⟨"プライバシー", "Privacy"⟩ [
    .linked [[
      .text ⟨"このサイトは Cookie を設定せず、スクリプトを実行せず、フォームやアクセス解析もありません。サイトは Cloudflare が配信しており、そのために Cloudflare は IP アドレスなどの接続情報を、",
             "This site sets no cookies, runs no scripts and has no forms or analytics. Cloudflare serves it and, to do so, processes connection data such as IP addresses under "⟩,
      .external (.https "www.cloudflare.com" ⟨"/privacypolicy/"⟩)
        ⟨"Cloudflare のプライバシーポリシー", "Cloudflare's own privacy policy"⟩,
      .text ⟨"に従って処理します。このサイトの閲覧によって、運営者が個人情報を受け取ることはありません。",
             ". We receive no personal data from your visit."⟩]]
  ],
  .section (some (NoGoals.Segment.lit "contact")) ⟨"連絡先", "Contact"⟩ [
    .linked [[
      .text ⟨"一般のお問い合わせは ", "General: "⟩,
      .mail "info@katayama.dev",
      .text ⟨" へ、セキュリティ上の問題の報告は ", ". Security reports: "⟩,
      .mail "security@katayama.dev",
      .text ⟨" へお送りください。報告の方法は、リポジトリの ", " (see "⟩,
      .external (.https "github.com" ⟨s!"{repoPath}/blob/main/SECURITY.md"⟩) (L.same "SECURITY.md"),
      .text ⟨" に記載しています。", " in the repository)."⟩]]
  ]
]

end NoGoalsSite.Bodies

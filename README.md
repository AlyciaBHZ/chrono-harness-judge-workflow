# chrono-harness-judge-workflow

判断分支、集成证据与退役条件。

在仓库根目录运行 `mise exec -- ./check.sh`。本仓的 mise 配置固定 Verus 版本，检查按变更验证分支、执行和证书及其消费者。

## 检查本地分支上下文的有效期

工作树生产者可调用 `chrono-judge-workflow check-observation-age`，通过标准输入提交一份 JSON。

```json
{"context":{"branch_started_at":"2026-01-01T00:00:00Z","observed_at":"2026-01-01T01:00:00Z"},"workflow":{"staleness":{"max_age_hours":1}}}
```

程序只比较调用方给出的 UTC 时间。有效期边界包含等于上限的时刻。有效时退出 0，过期时退出 1，输入或调用有误时退出 2。标准错误保存过期或失败的原因。

选择 CI 的 `full_contexts.worktree_origin.source = "github-branch-publication"` 时，宿主在 GitHub 生成的 PR 合并提交上执行集成检查。判官从原始事件和检测报告核对投稿仓库、分支、目标、运行和合并提交的两个父节点。目标分支的推送还需要已接纳 PR 的回执。输出保留实际投稿分支，并以 `branch.source = "github-branch-publication"` 标识该次检查。普通本地检出使用宿主登记的工作分支角色。两种来源都执行宿主登记的新鲜度与集成测试检查。

完整工作流通过项目判官的公开命令解释执行结果和验证收集证据。宿主从 chrono-harness-judge-projects 安装支持 `read-results-v1` 和 `check-collection-v1` 的发行。宿主可以在 tools 登记内用 ID `chrono-judge-projects` 指定 program。使用默认项目判官的宿主直接复用其登记的可执行路径和摘要。两项登记都缺席时，查询使用登记的执行环境 PATH。普通结果和历史凭证均以项目判官输出的规范化结果计算摘要。单独的分支有效期查询可直接运行。

workflow 使用宿主固定的 `chrono-judge-routes` 核对原始执行计划和操作回执。集成证据与交付复核都使用同一发行的 `check-plan-receipts-v1`、`plan-context-v1` 和 `collection-plan-v1`。计划顺序、回执匹配和参数展开由 routes 解释。workflow 核对交付上下文、测试完成情况、收集义务和原始报告，再产生工作流判定。

完整工作流还调用已固定的 registration 发行中的 `workflow-views-v1`。两个端点的原始登记从宿主指定提交读取。registration 解释登记、输入和退役声明，workflow 使用实际执行结果、旧成本和原始报告判定集成与交付。

分支历史核对使用 runner 的 `git-facts-v1` 操作 `reachable-difference-count`。两个固定提交分别作为 `include` 和 `exclude`。返回值为仅从前者可达的提交数，计入合并历史的所有父提交。判官用零判断祖先关系，并用同一计数检查落后阈值。本地工作树以启动分叉点为排除端；已经原始检测、事件与双亲提交核定的 GitHub 发布来源以本次受检候选为排除端。因此，无关目标提交已包含在固定 PR 合并树时，不会被计作该候选落后。原始发布分叉点仍保留，并继续核对共同祖先、截断历史、分支年龄与其他集成义务。已接纳 PR 的落地检查仍以原 PR 基线为计数起点，并核对实际落地端点。宿主升级工作流判官时须同时选择提供该操作的 runner。

本仓的生产清单、测试清单和锁文件仅引用本仓与第三方 Rust 包。完整判官从启动环境的 PATH 选择宿主安装的 `chrono-harness`。接受请求后，工作流判官核对该文件的 SHA-256 与请求中的 runner 摘要，随后使用固定的安装路径 读取固定 Git 事实、核对封存请求和原进程回执，并在交付复核期间保护原件。分支有效期查询仍可单独使用。两个提交端点、注册的工具和 SHA-256、证书中的结果摘要及各判官的原始进程继续参与集成与交付判定。

交付证书按 registration 返回的有效输入标识核对摘要。无标识字段时核对端点摘要，标记为 `chrono-effective-input-identity/v2` 时核对标识、schema 和端点的联合摘要；未知标识报错。

在实现 PR 中更新本产品能力的行为、验收条件和前置依赖。可在组织入口运行 `python3 spec/query.py list judge-workflow` 浏览本仓条款。[本产品规范](spec/catalog.json) · [SPEC 协议](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md)
